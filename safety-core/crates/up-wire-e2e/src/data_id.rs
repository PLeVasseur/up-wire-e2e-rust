// SPDX-License-Identifier: Apache-2.0
//! Canonical Data-ID derivation tuple and 32-bit digest prefix.
//!
//! Corresponds to `UPProtocol.Spec.Basics.Identity` (`derivationTag`, `authority`,
//! `uriBytes`, `resourceDomain`, `canonicalTuple`, `idPrefix`, and `deriveID` over
//! canonical endpoints).

use crate::checksum::{
    encode_u16_big_endian, encode_u32_big_endian, read_big_endian_field, sha256, u128_low_u32,
    u64_low_u8, usize_to_u64,
};

/// Domain separator prefix at the start of every Data-ID derivation tuple (`E2E.derivationTag`).
pub const DERIVATION_TAG: [u8; 16] = [
    0x55, 0x50, 0x2d, 0x45, 0x32, 0x45, 0x2d, 0x44, 0x41, 0x54, 0x41, 0x2d, 0x49, 0x44, 0, 1,
];

/// Maximum encoded byte length of a canonical derivation tuple (`16 + 1 + 136 + 2 + 1 + 136`).
pub const MAX_TUPLE_OCTETS: usize = 292;

/// Longest canonical authority, in octets.
const MAX_AUTHORITY_OCTETS: usize = 128;

/// Crate-internal message classification participating in Profile 1 Data-ID derivation.
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub(crate) enum TupleKind {
    /// Publish topic message (`tag = 1`).
    Publish,
    /// RPC request message (`tag = 2`).
    Request,
    /// RPC response message (`tag = 3`).
    Response,
    /// Notification message (`tag = 4`).
    Notification,
}

impl TupleKind {
    /// Wire tag byte encoded after the derivation separator.
    #[must_use]
    pub(crate) const fn wire_tag(self) -> u8 {
        match self {
            TupleKind::Publish => 1,
            TupleKind::Request => 2,
            TupleKind::Response => 3,
            TupleKind::Notification => 4,
        }
    }

    /// Decode a wire classification tag (`1..=4`) fail-closed into an internal kind.
    #[must_use]
    pub(crate) const fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(TupleKind::Publish),
            2 => Some(TupleKind::Request),
            3 => Some(TupleKind::Response),
            4 => Some(TupleKind::Notification),
            _ => None,
        }
    }
}

/// Canonical, locality-completed endpoint address fields (`E2E.Canonical`).
///
/// The field widths match the wire. The reserved values and the canonical authority
/// grammar are checked by [`Self::encode_bytes`] and by every Data-ID constructor.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(PartialEq, Eq, Hash))]
pub struct CanonicalEndpoint<'a> {
    /// Canonical authority octets (at most 128 bytes): empty local authority, lowercase
    /// unreserved host, canonical expanded IPv6 literal, or canonical lowercase IPvFuture literal.
    pub authority: &'a [u8],
    /// Entity type identifier (`0xffff` is reserved).
    pub type_id: u16,
    /// Concrete instance identifier (`0` and `0xffff` are reserved).
    pub instance_id: u16,
    /// Entity major version (`0xff` is reserved).
    pub major_version: u8,
    /// Resource identifier (`0xffff` is reserved).
    pub resource_id: u16,
}

/// Why an endpoint has no canonical encoding.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum EndpointError {
    /// The authority is longer than 128 octets.
    AuthorityTooLong,
    /// The authority contains a non-ASCII octet.
    AuthorityNotAscii,
    /// The authority violates the canonical uProtocol/E2E host grammar.
    InvalidAuthority,
    /// The type identifier is the reserved `0xffff`.
    ReservedType,
    /// The instance identifier is the reserved `0` or `0xffff`.
    ReservedInstance,
    /// The major version is the reserved `0xff`.
    ReservedMajorVersion,
    /// The resource identifier is the reserved `0xffff`.
    ReservedResource,
}

/// Why a Data-ID or its derivation tuple was refused.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum DataIdError {
    /// The message-kind tag is not in `1..=4`.
    UnknownKind,
    /// Requests and notifications need a fixed sink.
    MissingSink,
    /// Publish messages and responses have no fixed sink.
    UnexpectedSink,
    /// The source resource is outside the range of this message kind.
    SourceResource,
    /// The route resource is outside the range of this message kind.
    RouteResource,
    /// The sink resource is outside the range of this message kind.
    SinkResource,
    /// The source endpoint has no canonical encoding.
    Source(EndpointError),
    /// The sink endpoint has no canonical encoding.
    Sink(EndpointError),
}

/// Binary encoding of a validated canonical endpoint (`E2E.uriBytes`).
///
/// Constructed solely by [`CanonicalEndpoint::encode_bytes`], enforcing canonical
/// uProtocol/E2E authority validity (`len() <= 128`,
/// `usize::from(authority_len()) == authority_bytes().len()`) and in-range big-endian
/// identifier fields.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(PartialEq, Eq, Hash))]
pub struct EncodedEndpoint<'a> {
    authority_octet_len: u8,
    authority_slice: &'a [u8],
    encoded_fields: [u8; 7],
}

impl<'a> EncodedEndpoint<'a> {
    /// Validated authority octet length (`<= 128`).
    #[must_use]
    #[inline]
    pub const fn authority_len(&self) -> u8 {
        self.authority_octet_len
    }

    /// Validated canonical authority octets (`len() <= 128`).
    #[must_use]
    #[inline]
    pub const fn authority_bytes(&self) -> &'a [u8] {
        self.authority_slice
    }

    /// Big-endian `(type_id, instance_id, major_version, resource_id)` octets.
    #[must_use]
    #[inline]
    pub const fn field_octets(&self) -> [u8; 7] {
        self.encoded_fields
    }
}

fn is_all_ascii(bytes: &[u8]) -> bool {
    let mut idx: usize = 0;
    while let Some(&octet) = bytes.get(idx) {
        if octet >= 128 {
            return false;
        }
        idx = idx.saturating_add(1);
    }
    true
}

const fn is_lower_ascii(octet: u8) -> bool {
    b'a' <= octet && octet <= b'z'
}

const fn is_ascii_digit(octet: u8) -> bool {
    b'0' <= octet && octet <= b'9'
}

const fn is_lower_hex(octet: u8) -> bool {
    is_ascii_digit(octet) || (b'a' <= octet && octet <= b'f')
}

const fn is_host_char(octet: u8) -> bool {
    is_lower_ascii(octet) || is_ascii_digit(octet) || matches!(octet, b'-' | b'.' | b'_' | b'~')
}

const fn is_ipv_future_tail_char(octet: u8) -> bool {
    is_host_char(octet)
        || matches!(
            octet,
            b'!' | b'$' | b'&' | b'\'' | b'(' | b')' | b'*' | b'+' | b',' | b';' | b'=' | b':'
        )
}

/// True iff `inside` is a canonical expanded IPv6 literal (`8` groups of `4` lowercase
/// hexadecimal digits separated by `:`).
fn is_canonical_ipv6(inside: &[u8]) -> bool {
    if inside.len() != 39 {
        return false;
    }
    let mut idx: usize = 0;
    let mut group_pos: usize = 0;
    while let Some(&octet) = inside.get(idx) {
        if group_pos == 4 {
            if octet != b':' {
                return false;
            }
            group_pos = 0;
        } else {
            if !is_lower_hex(octet) {
                return false;
            }
            group_pos = group_pos.saturating_add(1);
        }
        idx = idx.saturating_add(1);
    }
    true
}

fn slice_byte(bytes: &[u8], idx: usize) -> Option<u8> {
    match bytes.get(idx) {
        Some(&octet) => Some(octet),
        None => None,
    }
}

/// Phase transition for the bytes after `'v'` in a canonical lowercase IPvFuture literal:
/// `0` = before first version hex digit, `1` = after >=1 version hex digit,
/// `2` = after `'.'` before first tail char, `3` = after >=1 tail char, `4` = invalid.
const fn step_ipv_future_phase(phase: u8, octet: u8) -> u8 {
    match phase {
        0 => {
            if is_lower_hex(octet) {
                1
            } else {
                4
            }
        }
        1 => {
            if octet == b'.' {
                2
            } else if is_lower_hex(octet) {
                1
            } else {
                4
            }
        }
        2 | 3 => {
            if is_ipv_future_tail_char(octet) {
                3
            } else {
                4
            }
        }
        _ => 4,
    }
}

/// True iff `inside` is a canonical lowercase IPvFuture literal
/// (`v<lower-hex>+.<lc-unreserved|sub-delims|:>+`).
fn is_canonical_ipv_future(inside: &[u8]) -> bool {
    match slice_byte(inside, 0) {
        Some(b'v') => {}
        _ => return false,
    }
    let mut idx: usize = 1;
    let mut phase: u8 = 0;
    while let Some(&octet) = inside.get(idx) {
        phase = step_ipv_future_phase(phase, octet);
        idx = idx.saturating_add(1);
    }
    phase == 3
}

/// True iff `bytes` satisfies the canonical uProtocol/E2E authority grammar
/// (`UPProtocol.Wires.E2E.authority s = some s`): empty local authority, lowercase
/// unreserved host (non-wildcard), canonical expanded IPv6 literal, or canonical
/// lowercase IPvFuture literal.
fn is_canonical_authority(bytes: &[u8]) -> bool {
    if bytes.len() >= 2 {
        let last = bytes.len().saturating_sub(1);
        let bracketed = match (slice_byte(bytes, 0), slice_byte(bytes, last)) {
            (Some(b'['), Some(b']')) => true,
            _ => false,
        };
        if bracketed {
            let inside = match bytes.get(1..last) {
                Some(slice) => slice,
                None => return false,
            };
            return is_canonical_ipv6(inside) || is_canonical_ipv_future(inside);
        }
    }
    let mut idx: usize = 0;
    while let Some(&octet) = bytes.get(idx) {
        if !is_host_char(octet) {
            return false;
        }
        idx = idx.saturating_add(1);
    }
    true
}

impl<'a> CanonicalEndpoint<'a> {
    /// Validates every field against canonical uProtocol/E2E authority and reserved-ID rules
    /// and encodes the endpoint (`E2E.authority` + `E2E.uriBytes`).
    ///
    /// # Errors
    ///
    /// The first [`EndpointError`] in field order.
    pub fn encode_bytes(self) -> Result<EncodedEndpoint<'a>, EndpointError> {
        if self.authority.len() > MAX_AUTHORITY_OCTETS {
            return Err(EndpointError::AuthorityTooLong);
        }
        if !is_all_ascii(self.authority) {
            return Err(EndpointError::AuthorityNotAscii);
        }
        if !is_canonical_authority(self.authority) {
            return Err(EndpointError::InvalidAuthority);
        }
        if self.type_id == 0xffff {
            return Err(EndpointError::ReservedType);
        }
        if self.instance_id == 0 || self.instance_id == 0xffff {
            return Err(EndpointError::ReservedInstance);
        }
        if self.major_version == 0xff {
            return Err(EndpointError::ReservedMajorVersion);
        }
        if self.resource_id == 0xffff {
            return Err(EndpointError::ReservedResource);
        }
        let [t0, t1] = encode_u16_big_endian(self.type_id);
        let [i0, i1] = encode_u16_big_endian(self.instance_id);
        let [r0, r1] = encode_u16_big_endian(self.resource_id);
        Ok(EncodedEndpoint {
            authority_octet_len: u64_low_u8(usize_to_u64(self.authority.len())),
            authority_slice: self.authority,
            encoded_fields: [t0, t1, i0, i1, self.major_version, r0, r1],
        })
    }
}

/// 32-bit E2E Profile 1 numerical Data-ID (`E2E.idPrefix` / `E2E.deriveID`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct DataId {
    /// Raw 32-bit numerical identifier.
    pub raw: u32,
}

impl DataId {
    /// Wrap a raw 32-bit numerical Data-ID.
    pub const fn new(raw: u32) -> Self {
        Self { raw }
    }

    /// Extract the big-endian first four octets of a 32-byte SHA-256 digest (`E2E.idPrefix`).
    pub fn from_digest(digest: &[u8; 32]) -> Self {
        Self {
            raw: u128_low_u32(read_big_endian_field(digest, 0, 4)),
        }
    }

    /// Encode this Data-ID in network (big-endian) byte order.
    #[must_use]
    #[inline]
    pub const fn to_big_endian(self) -> [u8; 4] {
        encode_u32_big_endian(self.raw)
    }

    /// Derive the numerical Data-ID for a Publish topic message (`tag = 1`, no fixed sink).
    ///
    /// # Errors
    ///
    /// The [`DataIdError`] of [`DataIdTuple::for_publish`].
    ///
    /// ```
    /// use up_wire_e2e::{CanonicalEndpoint, DataId, DataIdError, DataIdTuple};
    ///
    /// let source = CanonicalEndpoint {
    ///     authority: b"veh.example",
    ///     type_id: 0x1234,
    ///     instance_id: 1,
    ///     major_version: 2,
    ///     resource_id: 0x8001,
    /// };
    /// let id = DataId::derive_publish(source, 0x8001)?;
    /// assert_eq!(id, DataIdTuple::for_publish(source, 0x8001)?.derive_id());
    /// // A method resource is not a topic.
    /// let refused = DataId::derive_publish(source, 0x0001);
    /// assert_eq!(refused, Err(DataIdError::RouteResource));
    /// # Ok::<(), DataIdError>(())
    /// ```
    pub fn derive_publish(
        source: CanonicalEndpoint<'_>,
        route_resource: u16,
    ) -> Result<Self, DataIdError> {
        match DataIdTuple::for_publish(source, route_resource) {
            Ok(tuple) => Ok(tuple.derive_id()),
            Err(error) => Err(error),
        }
    }

    /// Derive the numerical Data-ID for an RPC Request message (`tag = 2`, fixed method sink).
    ///
    /// # Errors
    ///
    /// The [`DataIdError`] of [`DataIdTuple::for_request`].
    pub fn derive_request(
        source: CanonicalEndpoint<'_>,
        route_resource: u16,
        sink: CanonicalEndpoint<'_>,
    ) -> Result<Self, DataIdError> {
        match DataIdTuple::for_request(source, route_resource, sink) {
            Ok(tuple) => Ok(tuple.derive_id()),
            Err(error) => Err(error),
        }
    }

    /// Derive the numerical Data-ID for an RPC Response message (`tag = 3`, no fixed sink).
    ///
    /// # Errors
    ///
    /// The [`DataIdError`] of [`DataIdTuple::for_response`].
    pub fn derive_response(
        source: CanonicalEndpoint<'_>,
        route_resource: u16,
    ) -> Result<Self, DataIdError> {
        match DataIdTuple::for_response(source, route_resource) {
            Ok(tuple) => Ok(tuple.derive_id()),
            Err(error) => Err(error),
        }
    }

    /// Derive the numerical Data-ID for a Notification message (`tag = 4`, fixed resource-0 sink).
    ///
    /// # Errors
    ///
    /// The [`DataIdError`] of [`DataIdTuple::for_notification`].
    pub fn derive_notification(
        source: CanonicalEndpoint<'_>,
        route_resource: u16,
        sink: CanonicalEndpoint<'_>,
    ) -> Result<Self, DataIdError> {
        match DataIdTuple::for_notification(source, route_resource, sink) {
            Ok(tuple) => Ok(tuple.derive_id()),
            Err(error) => Err(error),
        }
    }

    /// Derive the numerical Data-ID from an explicit message-kind tag (`E2E.deriveID`).
    ///
    /// # Errors
    ///
    /// The [`DataIdError`] of [`DataIdTuple::from_wire_tag`].
    pub fn derive_from_wire_tag(
        kind_tag: u8,
        source: CanonicalEndpoint<'_>,
        route_resource: u16,
        sink: Option<CanonicalEndpoint<'_>>,
    ) -> Result<Self, DataIdError> {
        match DataIdTuple::from_wire_tag(kind_tag, source, route_resource, sink) {
            Ok(tuple) => Ok(tuple.derive_id()),
            Err(error) => Err(error),
        }
    }
}

/// Resource numbers whose combination decides which message kinds are legal
/// (`E2E.resourceDomain`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct RouteResources {
    /// Resource of the source endpoint.
    pub source: u16,
    /// Resource that names the route.
    pub route: u16,
    /// Resource of the fixed sink, if the message kind has one.
    pub sink: Option<u16>,
}

/// Canonical derivation bytes of one [`DataIdTuple`].
///
/// Neither `Copy` nor `Clone`: it owns a 292-octet buffer.
///
/// ```compile_fail,E0599
/// fn duplicate(value: up_wire_e2e::DataIdTupleBytes) {
///     let _ = value.clone();
/// }
/// ```
///
/// ```compile_fail,E0382
/// fn twice(value: up_wire_e2e::DataIdTupleBytes) {
///     let moved = value;
///     let _again = value;
///     let _ = moved;
/// }
/// ```
#[must_use]
#[cfg_attr(not(charon), derive(PartialEq, Eq, Hash))]
pub struct DataIdTupleBytes {
    // Octets past `active_len` stay zero, so derived equality compares contents.
    octets: [u8; MAX_TUPLE_OCTETS],
    active_len: usize,
}

impl DataIdTupleBytes {
    /// The canonical derivation bytes, without padding.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        match self.octets.get(..self.active_len) {
            Some(bytes) => bytes,
            None => &[],
        }
    }
}

/// Validated canonical Data-ID derivation tuple (`E2E.canonicalTuple`).
///
/// Constructed solely through validated constructors (`for_publish`, `for_request`,
/// `for_response`, `for_notification`, `from_wire_tag`), guaranteeing `kind_tag() in 1..=4`,
/// validated canonical endpoints, legal resource-domain / sink pairing, and materialized
/// byte length `<= MAX_TUPLE_OCTETS` (`292`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct DataIdTuple<'a> {
    kind_wire_tag: u8,
    source_endpoint: EncodedEndpoint<'a>,
    route_wire_octets: [u8; 2],
    sink_endpoint: Option<EncodedEndpoint<'a>>,
}

#[inline(always)]
pub(crate) fn write_slice(dest: &mut [u8], offset: usize, src: &[u8]) {
    let mut idx: usize = 0;
    while let Some(&octet) = src.get(idx) {
        if let Some(slot) = dest.get_mut(offset.saturating_add(idx)) {
            *slot = octet;
        }
        idx = idx.saturating_add(1);
    }
}

#[inline(always)]
fn write_encoded_endpoint(dest: &mut [u8], offset: usize, endpoint: EncodedEndpoint<'_>) -> usize {
    write_slice(dest, offset, &[endpoint.authority_octet_len]);
    let after_len = offset.saturating_add(1);
    write_slice(dest, after_len, endpoint.authority_slice);
    let after_auth = after_len.saturating_add(endpoint.authority_slice.len());
    write_slice(dest, after_auth, &endpoint.encoded_fields);
    after_auth.saturating_add(7)
}

/// Topic source and route resources, checked in that order.
const fn check_topic_route(resources: RouteResources) -> Result<(), DataIdError> {
    if !DataIdTuple::is_topic_resource(resources.source) {
        return Err(DataIdError::SourceResource);
    }
    if !DataIdTuple::is_topic_resource(resources.route) {
        return Err(DataIdError::RouteResource);
    }
    Ok(())
}

/// Message-kind resource domain and sink presence (`E2E.resourceDomain`).
///
/// Sink presence is checked first, then at most two kinds per branch: no `match`
/// compares the kind against four constants, so no target gets a jump table.
const fn check_kind_resources(
    kind: TupleKind,
    resources: RouteResources,
) -> Result<(), DataIdError> {
    match resources.sink {
        None => match kind {
            TupleKind::Publish => check_topic_route(resources),
            TupleKind::Response => {
                if !DataIdTuple::is_method_resource(resources.source) {
                    return Err(DataIdError::SourceResource);
                }
                if !DataIdTuple::is_method_resource(resources.route) {
                    return Err(DataIdError::RouteResource);
                }
                Ok(())
            }
            _ => Err(DataIdError::MissingSink),
        },
        Some(sink) => match kind {
            TupleKind::Notification => match check_topic_route(resources) {
                Ok(()) if sink == 0 => Ok(()),
                Ok(()) => Err(DataIdError::SinkResource),
                Err(error) => Err(error),
            },
            TupleKind::Request => {
                if resources.source != 0 {
                    return Err(DataIdError::SourceResource);
                }
                if !DataIdTuple::is_method_resource(resources.route) {
                    return Err(DataIdError::RouteResource);
                }
                if !DataIdTuple::is_method_resource(sink) {
                    return Err(DataIdError::SinkResource);
                }
                Ok(())
            }
            _ => Err(DataIdError::UnexpectedSink),
        },
    }
}

impl<'a> DataIdTuple<'a> {
    /// Message classification wire byte (`1..=4`).
    #[must_use]
    #[inline]
    pub const fn kind_tag(&self) -> u8 {
        self.kind_wire_tag
    }

    /// Validated encoded source endpoint.
    #[inline]
    pub const fn sender(&self) -> EncodedEndpoint<'a> {
        self.source_endpoint
    }

    /// Big-endian 16-bit route resource number.
    #[must_use]
    #[inline]
    pub const fn route_octets(&self) -> [u8; 2] {
        self.route_wire_octets
    }

    /// Optional validated encoded fixed sink endpoint.
    #[must_use]
    #[inline]
    pub const fn sink(&self) -> Option<EncodedEndpoint<'a>> {
        self.sink_endpoint
    }

    /// True iff `resource` is in the concrete topic range `[0x8000, 0xffff)`.
    #[must_use]
    pub const fn is_topic_resource(resource: u16) -> bool {
        0x8000 <= resource && resource < 0xffff
    }

    /// True iff `resource` is in the concrete method range `[1, 0x7fff]`.
    #[must_use]
    pub const fn is_method_resource(resource: u16) -> bool {
        1 <= resource && resource <= 0x7fff
    }

    /// Checks sink presence and resource ranges for an explicit message-kind tag
    /// (`E2E.resourceDomain`).
    ///
    /// # Errors
    ///
    /// [`DataIdError::UnknownKind`], then [`DataIdError::MissingSink`] or
    /// [`DataIdError::UnexpectedSink`], then [`DataIdError::SourceResource`],
    /// [`DataIdError::RouteResource`] or [`DataIdError::SinkResource`].
    ///
    /// ```
    /// use up_wire_e2e::{DataIdError, DataIdTuple, RouteResources};
    ///
    /// // Publish (tag 1): topic source and route, no sink.
    /// let publish = RouteResources { source: 0x8001, route: 0x8001, sink: None };
    /// assert_eq!(DataIdTuple::check_wire_resources(1, publish), Ok(()));
    /// assert_eq!(DataIdTuple::check_wire_resources(4, publish), Err(DataIdError::MissingSink));
    /// // Request (tag 2): source resource 0, method route and sink.
    /// let request = RouteResources { source: 0, route: 7, sink: Some(7) };
    /// assert_eq!(DataIdTuple::check_wire_resources(2, request), Ok(()));
    /// assert_eq!(DataIdTuple::check_wire_resources(5, request), Err(DataIdError::UnknownKind));
    /// ```
    pub const fn check_wire_resources(
        kind_tag: u8,
        resources: RouteResources,
    ) -> Result<(), DataIdError> {
        match TupleKind::from_wire_tag(kind_tag) {
            Some(kind) => check_kind_resources(kind, resources),
            None => Err(DataIdError::UnknownKind),
        }
    }

    pub(crate) fn build_inner(
        kind: TupleKind,
        source: CanonicalEndpoint<'a>,
        route_resource: u16,
        sink: Option<CanonicalEndpoint<'a>>,
    ) -> Result<Self, DataIdError> {
        let resources = RouteResources {
            source: source.resource_id,
            route: route_resource,
            sink: match sink {
                Some(dest) => Some(dest.resource_id),
                None => None,
            },
        };
        match check_kind_resources(kind, resources) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        let source_endpoint = match source.encode_bytes() {
            Ok(encoded) => encoded,
            Err(error) => return Err(DataIdError::Source(error)),
        };
        let sink_endpoint = match sink {
            None => None,
            Some(dest) => match dest.encode_bytes() {
                Ok(encoded) => Some(encoded),
                Err(error) => return Err(DataIdError::Sink(error)),
            },
        };
        Ok(Self {
            kind_wire_tag: kind.wire_tag(),
            source_endpoint,
            route_wire_octets: encode_u16_big_endian(route_resource),
            sink_endpoint,
        })
    }

    /// Builds the derivation tuple of a Publish topic message (`tag = 1`).
    ///
    /// # Errors
    ///
    /// [`DataIdError::SourceResource`], [`DataIdError::RouteResource`] or
    /// [`DataIdError::Source`].
    pub fn for_publish(
        source: CanonicalEndpoint<'a>,
        route_resource: u16,
    ) -> Result<Self, DataIdError> {
        Self::build_inner(TupleKind::Publish, source, route_resource, None)
    }

    /// Builds the derivation tuple of an RPC Request message (`tag = 2`).
    ///
    /// # Errors
    ///
    /// [`DataIdError::SourceResource`], [`DataIdError::RouteResource`],
    /// [`DataIdError::SinkResource`], [`DataIdError::Source`] or
    /// [`DataIdError::Sink`].
    pub fn for_request(
        source: CanonicalEndpoint<'a>,
        route_resource: u16,
        sink: CanonicalEndpoint<'a>,
    ) -> Result<Self, DataIdError> {
        Self::build_inner(TupleKind::Request, source, route_resource, Some(sink))
    }

    /// Builds the derivation tuple of an RPC Response message (`tag = 3`).
    ///
    /// # Errors
    ///
    /// [`DataIdError::SourceResource`], [`DataIdError::RouteResource`] or
    /// [`DataIdError::Source`].
    pub fn for_response(
        source: CanonicalEndpoint<'a>,
        route_resource: u16,
    ) -> Result<Self, DataIdError> {
        Self::build_inner(TupleKind::Response, source, route_resource, None)
    }

    /// Builds the derivation tuple of a Notification message (`tag = 4`).
    ///
    /// # Errors
    ///
    /// [`DataIdError::SourceResource`], [`DataIdError::RouteResource`],
    /// [`DataIdError::SinkResource`], [`DataIdError::Source`] or
    /// [`DataIdError::Sink`].
    pub fn for_notification(
        source: CanonicalEndpoint<'a>,
        route_resource: u16,
        sink: CanonicalEndpoint<'a>,
    ) -> Result<Self, DataIdError> {
        Self::build_inner(TupleKind::Notification, source, route_resource, Some(sink))
    }

    /// Builds a derivation tuple from an explicit message-kind tag (`E2E.canonicalTuple`).
    ///
    /// # Errors
    ///
    /// The errors of [`Self::check_wire_resources`], then [`DataIdError::Source`]
    /// or [`DataIdError::Sink`].
    pub fn from_wire_tag(
        kind_tag: u8,
        source: CanonicalEndpoint<'a>,
        route_resource: u16,
        sink: Option<CanonicalEndpoint<'a>>,
    ) -> Result<Self, DataIdError> {
        match TupleKind::from_wire_tag(kind_tag) {
            Some(kind) => Self::build_inner(kind, source, route_resource, sink),
            None => Err(DataIdError::UnknownKind),
        }
    }

    /// Writes out the canonical derivation byte sequence.
    #[inline(always)]
    pub fn materialize(self) -> DataIdTupleBytes {
        // Built inside the returned value, so returning it is a copy of equal size that LLVM
        // elides once inlined: no memcpy of the 292-byte buffer is linked.
        let mut out = DataIdTupleBytes {
            octets: [0u8; MAX_TUPLE_OCTETS],
            active_len: 0,
        };
        out.active_len = self.write_tuple(&mut out.octets);
        out
    }

    /// Write the canonical derivation bytes into `buffer`, returning their length.
    #[inline(always)]
    fn write_tuple(self, buffer: &mut [u8; MAX_TUPLE_OCTETS]) -> usize {
        write_slice(buffer, 0, &DERIVATION_TAG);
        write_slice(buffer, 16, &[self.kind_wire_tag]);
        let after_sender = write_encoded_endpoint(buffer, 17, self.source_endpoint);
        write_slice(buffer, after_sender, &self.route_wire_octets);
        let after_route = after_sender.saturating_add(2);
        match self.sink_endpoint {
            None => {
                write_slice(buffer, after_route, &[0]);
                after_route.saturating_add(1)
            }
            Some(dest) => {
                write_slice(buffer, after_route, &[1]);
                write_encoded_endpoint(buffer, after_route.saturating_add(1), dest)
            }
        }
    }

    /// Hashes the canonical derivation bytes into the numerical Data-ID.
    pub fn derive_id(self) -> DataId {
        let tuple = self.materialize();
        match sha256(tuple.as_bytes()) {
            Some(digest) => DataId::from_digest(&digest),
            // Unreachable: `tuple.as_bytes().len() <= MAX_TUPLE_OCTETS (292) < 2^61`.
            None => DataId::new(0),
        }
    }
}

#[cfg(not(charon))]
impl core::fmt::Debug for CanonicalEndpoint<'_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("CanonicalEndpoint")
            .field(
                "authority",
                &format_args!("\"{}\"", self.authority.escape_ascii()),
            )
            .field("type_id", &self.type_id)
            .field("instance_id", &self.instance_id)
            .field("major_version", &self.major_version)
            .field("resource_id", &self.resource_id)
            .finish()
    }
}

#[cfg(not(charon))]
impl core::fmt::Debug for EncodedEndpoint<'_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("EncodedEndpoint")
            .field(
                "authority",
                &format_args!("\"{}\"", self.authority_slice.escape_ascii()),
            )
            .field("fields", &self.encoded_fields)
            .finish()
    }
}

#[cfg(not(charon))]
impl core::fmt::Debug for DataIdTupleBytes {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("DataIdTupleBytes")
            .field("len", &self.active_len)
            .finish()
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for DataId {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "0x{:08x}", self.raw)
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for EndpointError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::AuthorityTooLong => "authority is longer than 128 octets",
            Self::AuthorityNotAscii => "authority contains a non-ASCII octet",
            Self::InvalidAuthority => "authority violates the canonical uProtocol host grammar",
            Self::ReservedType => "type identifier 0xffff is reserved",
            Self::ReservedInstance => "instance identifiers 0 and 0xffff are reserved",
            Self::ReservedMajorVersion => "major version 0xff is reserved",
            Self::ReservedResource => "resource identifier 0xffff is reserved",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for EndpointError {}

#[cfg(not(charon))]
impl core::fmt::Display for DataIdError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::UnknownKind => "message-kind tag is not in 1..=4",
            Self::MissingSink => "this message kind needs a fixed sink",
            Self::UnexpectedSink => "this message kind has no fixed sink",
            Self::SourceResource => "source resource is out of range for this message kind",
            Self::RouteResource => "route resource is out of range for this message kind",
            Self::SinkResource => "sink resource is out of range for this message kind",
            Self::Source(_) => "source endpoint has no canonical encoding",
            Self::Sink(_) => "sink endpoint has no canonical encoding",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for DataIdError {
    #[inline]
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Source(error) | Self::Sink(error) => Some(error),
            _ => None,
        }
    }
}
