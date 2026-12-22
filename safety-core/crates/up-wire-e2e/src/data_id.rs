// SPDX-License-Identifier: Apache-2.0
//! Canonical Data-ID derivation tuple and 32-bit digest prefix.
//!
//! Corresponds to `UPProtocol.Spec.Wires.Identity` (`derivationTag`, `uriBytes`,
//! `resourceDomain`, `canonicalTuple`, `idPrefix`, and `deriveID` over canonical endpoints).

use crate::checksum::{
    encode_u16_big_endian, encode_u32_big_endian, read_big_endian_field, sha256,
};

/// Domain separator prefix at the start of every Data-ID derivation tuple (`E2E.derivationTag`).
pub const DERIVATION_TAG: [u8; 16] = [
    0x55, 0x50, 0x2d, 0x45, 0x32, 0x45, 0x2d, 0x44, 0x41, 0x54, 0x41, 0x2d, 0x49, 0x44, 0, 1,
];

/// Maximum encoded byte length of a canonical derivation tuple (`16 + 1 + 136 + 2 + 1 + 136`).
pub const MAX_TUPLE_OCTETS: usize = 292;

/// Crate-internal message classification participating in Profile 1 Data-ID derivation.
///
/// Kept `pub(crate)` so this zero-dependency slice never redefines `up_core::attributes::UMessageType`
/// in its public API; `E01` will additively wire `DataIdTuple::build` / `DataId::derive` over
/// `UMessageType`.
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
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
    pub(crate) fn wire_tag(self) -> u8 {
        match self {
            TupleKind::Publish => 1,
            TupleKind::Request => 2,
            TupleKind::Response => 3,
            TupleKind::Notification => 4,
        }
    }

    /// Decode a wire classification tag (`1..=4`) fail-closed into an internal kind.
    #[must_use]
    pub(crate) fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(TupleKind::Publish),
            2 => Some(TupleKind::Request),
            3 => Some(TupleKind::Response),
            4 => Some(TupleKind::Notification),
            _ => None,
        }
    }
}

/// Unvalidated canonical, locality-completed endpoint address fields (`E2E.Canonical`).
///
/// Field range and ASCII authority invariants are checked by [`Self::encode_bytes`].
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct CanonicalEndpoint<'a> {
    /// Canonical ASCII authority octets (at most 128 bytes).
    pub authority: &'a [u8],
    /// Entity type identifier (`< 0xffff`).
    pub type_id: u64,
    /// Concrete instance identifier (`1..0xffff`).
    pub instance_id: u64,
    /// Entity major version (`< 0xff`).
    pub major_version: u64,
    /// Resource identifier (`< 0xffff`).
    pub resource_id: u64,
}

/// Binary encoding of a validated canonical endpoint (`E2E.uriBytes`).
///
/// Constructed solely by [`CanonicalEndpoint::encode_bytes`], enforcing ASCII authority
/// octets of length `<= 128` (`authority_len() as usize == authority_bytes().len()`) and
/// in-range big-endian identifier fields.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct EncodedEndpoint<'a> {
    authority_octet_len: u8,
    authority_slice: &'a [u8],
    encoded_fields: [u8; 7],
}

impl<'a> EncodedEndpoint<'a> {
    /// Validated authority octet length (`<= 128`).
    #[must_use]
    #[inline]
    pub fn authority_len(&self) -> u8 {
        self.authority_octet_len
    }

    /// Validated ASCII authority octets (`len() <= 128`).
    #[must_use]
    #[inline]
    pub fn authority_bytes(&self) -> &'a [u8] {
        self.authority_slice
    }

    /// Big-endian `(type_id, instance_id, major_version, resource_id)` octets.
    #[must_use]
    #[inline]
    pub fn field_octets(&self) -> [u8; 7] {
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

impl<'a> CanonicalEndpoint<'a> {
    /// Validate range bounds and encode into canonical binary form (`E2E.uriBytes`).
    #[must_use]
    pub fn encode_bytes(self) -> Option<EncodedEndpoint<'a>> {
        if self.authority.len() <= 128
            && is_all_ascii(self.authority)
            && self.type_id < 0xffff
            && 1 <= self.instance_id
            && self.instance_id < 0xffff
            && self.major_version < 0xff
            && self.resource_id < 0xffff
        {
            let [t0, t1] = encode_u16_big_endian(self.type_id as u16);
            let [i0, i1] = encode_u16_big_endian(self.instance_id as u16);
            let [r0, r1] = encode_u16_big_endian(self.resource_id as u16);
            Some(EncodedEndpoint {
                authority_octet_len: self.authority.len() as u8,
                authority_slice: self.authority,
                encoded_fields: [t0, t1, i0, i1, self.major_version as u8, r0, r1],
            })
        } else {
            None
        }
    }
}

/// 32-bit E2E Profile 1 numerical Data-ID (`E2E.idPrefix` / `E2E.deriveID`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct DataId {
    /// Raw 32-bit numerical identifier.
    pub raw: u32,
}

impl DataId {
    /// Wrap a raw 32-bit numerical Data-ID.
    #[must_use = "use the constructed DataId"]
    pub fn new(raw: u32) -> Self {
        Self { raw }
    }

    /// Extract the big-endian first four octets of a 32-byte SHA-256 digest (`E2E.idPrefix`).
    #[must_use = "use the derived DataId prefix"]
    pub fn from_digest(digest: &[u8; 32]) -> Self {
        Self {
            raw: read_big_endian_field(digest, 0, 4) as u32,
        }
    }

    /// Encode this Data-ID in network (big-endian) byte order.
    #[must_use]
    #[inline]
    pub fn to_big_endian(self) -> [u8; 4] {
        encode_u32_big_endian(self.raw)
    }

    /// Derive the numerical Data-ID for a Publish topic message (`tag = 1`, no fixed sink).
    ///
    /// # Examples
    ///
    /// ```
    /// use up_wire_e2e::data_id::{CanonicalEndpoint, DataId, DataIdTuple};
    ///
    /// let source = CanonicalEndpoint {
    ///     authority: b"veh.example",
    ///     type_id: 0x1234,
    ///     instance_id: 1,
    ///     major_version: 2,
    ///     resource_id: 0x8001,
    /// };
    /// let id = DataId::derive_publish(source, 0x8001);
    /// let tuple = DataIdTuple::for_publish(source, 0x8001);
    /// assert!(matches!((id, tuple), (Some(a), Some(t)) if a.raw == t.derive_id().raw));
    /// // A method resource is not a topic: fail closed.
    /// assert!(DataId::derive_publish(source, 0x0001).is_none());
    /// ```
    #[must_use]
    pub fn derive_publish(source: CanonicalEndpoint<'_>, route_resource: u64) -> Option<Self> {
        match DataIdTuple::for_publish(source, route_resource) {
            Some(tuple) => Some(tuple.derive_id()),
            None => None,
        }
    }

    /// Derive the numerical Data-ID for an RPC Request message (`tag = 2`, fixed method sink).
    #[must_use]
    pub fn derive_request(
        source: CanonicalEndpoint<'_>,
        route_resource: u64,
        sink: CanonicalEndpoint<'_>,
    ) -> Option<Self> {
        match DataIdTuple::for_request(source, route_resource, sink) {
            Some(tuple) => Some(tuple.derive_id()),
            None => None,
        }
    }

    /// Derive the numerical Data-ID for an RPC Response message (`tag = 3`, no fixed sink).
    #[must_use]
    pub fn derive_response(source: CanonicalEndpoint<'_>, route_resource: u64) -> Option<Self> {
        match DataIdTuple::for_response(source, route_resource) {
            Some(tuple) => Some(tuple.derive_id()),
            None => None,
        }
    }

    /// Derive the numerical Data-ID for a Notification message (`tag = 4`, fixed resource-0 sink).
    #[must_use]
    pub fn derive_notification(
        source: CanonicalEndpoint<'_>,
        route_resource: u64,
        sink: CanonicalEndpoint<'_>,
    ) -> Option<Self> {
        match DataIdTuple::for_notification(source, route_resource, sink) {
            Some(tuple) => Some(tuple.derive_id()),
            None => None,
        }
    }

    /// Derive the numerical Data-ID from an explicit wire message-kind tag (`1..=4`), rejecting
    /// unrecognized tags or mismatched sink presence fail-closed (`E2E.deriveID`).
    #[must_use]
    pub fn derive_from_wire_tag(
        kind_tag: u8,
        source: CanonicalEndpoint<'_>,
        route_resource: u64,
        sink: Option<CanonicalEndpoint<'_>>,
    ) -> Option<Self> {
        match DataIdTuple::from_wire_tag(kind_tag, source, route_resource, sink) {
            Some(tuple) => Some(tuple.derive_id()),
            None => None,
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
#[cfg_attr(not(charon), derive(Debug))]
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

impl<'a> DataIdTuple<'a> {
    /// Message classification wire byte (`1..=4`).
    #[must_use]
    #[inline]
    pub fn kind_tag(&self) -> u8 {
        self.kind_wire_tag
    }

    /// Validated encoded source endpoint.
    #[must_use = "use the validated sender endpoint"]
    #[inline]
    pub fn sender(&self) -> EncodedEndpoint<'a> {
        self.source_endpoint
    }

    /// Big-endian 16-bit route resource number.
    #[must_use]
    #[inline]
    pub fn route_octets(&self) -> [u8; 2] {
        self.route_wire_octets
    }

    /// Optional validated encoded fixed sink endpoint.
    #[must_use]
    #[inline]
    pub fn sink(&self) -> Option<EncodedEndpoint<'a>> {
        self.sink_endpoint
    }

    /// True iff `resource` is in the concrete topic range `[0x8000, 0xffff)`.
    #[must_use]
    pub fn is_topic_resource(resource: u64) -> bool {
        0x8000 <= resource && resource < 0xffff
    }

    /// True iff `resource` is in the concrete method range `[1, 0x7fff]`.
    #[must_use]
    pub fn is_method_resource(resource: u64) -> bool {
        1 <= resource && resource <= 0x7fff
    }

    #[must_use]
    pub(crate) fn is_valid_resource_domain_inner(
        kind: TupleKind,
        source_resource: u64,
        route_resource: u64,
        sink_resource: Option<u64>,
    ) -> bool {
        // Sink presence first, then at most two kinds per branch: no `match` compares the kind
        // against four constants, so no target gets a jump table.
        match sink_resource {
            None => match kind {
                TupleKind::Publish => {
                    Self::is_topic_resource(source_resource)
                        && Self::is_topic_resource(route_resource)
                }
                TupleKind::Response => {
                    Self::is_method_resource(source_resource)
                        && Self::is_method_resource(route_resource)
                }
                _ => false,
            },
            Some(dest_res) => match kind {
                TupleKind::Notification => {
                    Self::is_topic_resource(source_resource)
                        && Self::is_topic_resource(route_resource)
                        && dest_res == 0
                }
                TupleKind::Request => {
                    source_resource == 0
                        && Self::is_method_resource(route_resource)
                        && Self::is_method_resource(dest_res)
                }
                _ => false,
            },
        }
    }

    /// Check message-kind resource domain and fixed-sink presence rules for an explicit wire tag
    /// (`1..=4`), rejecting unrecognized tags fail-closed (`E2E.resourceDomain`).
    ///
    /// # Examples
    ///
    /// ```
    /// use up_wire_e2e::DataIdTuple;
    ///
    /// // Publish (tag 1): topic source and route, no sink.
    /// assert!(DataIdTuple::is_valid_wire_resource_domain(1, 0x8001, 0x8001, None));
    /// assert!(!DataIdTuple::is_valid_wire_resource_domain(1, 0x8001, 0x8001, Some(0)));
    /// // Request (tag 2): source resource 0, method route and sink.
    /// assert!(DataIdTuple::is_valid_wire_resource_domain(2, 0, 0x0007, Some(0x0007)));
    /// // Unknown wire tags are refused.
    /// assert!(!DataIdTuple::is_valid_wire_resource_domain(5, 0x8001, 0x8001, None));
    /// ```
    #[must_use]
    pub fn is_valid_wire_resource_domain(
        kind_tag: u8,
        source_resource: u64,
        route_resource: u64,
        sink_resource: Option<u64>,
    ) -> bool {
        match TupleKind::from_wire_tag(kind_tag) {
            Some(kind) => Self::is_valid_resource_domain_inner(
                kind,
                source_resource,
                route_resource,
                sink_resource,
            ),
            None => false,
        }
    }

    #[must_use]
    pub(crate) fn build_inner(
        kind: TupleKind,
        source: CanonicalEndpoint<'a>,
        route_resource: u64,
        sink: Option<CanonicalEndpoint<'a>>,
    ) -> Option<Self> {
        let sink_resource = match sink {
            Some(dest) => Some(dest.resource_id),
            None => None,
        };
        if !Self::is_valid_resource_domain_inner(
            kind,
            source.resource_id,
            route_resource,
            sink_resource,
        ) {
            return None;
        }
        let Some(source_endpoint) = source.encode_bytes() else {
            return None;
        };
        let sink_endpoint = match sink {
            None => None,
            Some(dest) => match dest.encode_bytes() {
                Some(encoded) => Some(encoded),
                None => return None,
            },
        };
        Some(Self {
            kind_wire_tag: kind.wire_tag(),
            source_endpoint,
            route_wire_octets: encode_u16_big_endian(route_resource as u16),
            sink_endpoint,
        })
    }

    /// Validate domain constraints and construct a Publish topic derivation tuple (`tag = 1`).
    #[must_use]
    pub fn for_publish(source: CanonicalEndpoint<'a>, route_resource: u64) -> Option<Self> {
        Self::build_inner(TupleKind::Publish, source, route_resource, None)
    }

    /// Validate domain constraints and construct an RPC Request derivation tuple (`tag = 2`).
    #[must_use]
    pub fn for_request(
        source: CanonicalEndpoint<'a>,
        route_resource: u64,
        sink: CanonicalEndpoint<'a>,
    ) -> Option<Self> {
        Self::build_inner(TupleKind::Request, source, route_resource, Some(sink))
    }

    /// Validate domain constraints and construct an RPC Response derivation tuple (`tag = 3`).
    #[must_use]
    pub fn for_response(source: CanonicalEndpoint<'a>, route_resource: u64) -> Option<Self> {
        Self::build_inner(TupleKind::Response, source, route_resource, None)
    }

    /// Validate domain constraints and construct a Notification derivation tuple (`tag = 4`).
    #[must_use]
    pub fn for_notification(
        source: CanonicalEndpoint<'a>,
        route_resource: u64,
        sink: CanonicalEndpoint<'a>,
    ) -> Option<Self> {
        Self::build_inner(TupleKind::Notification, source, route_resource, Some(sink))
    }

    /// Validate domain constraints and build a canonical derivation tuple from an explicit wire
    /// message-kind tag (`1..=4`), rejecting unrecognized tags fail-closed (`E2E.canonicalTuple`).
    #[must_use]
    pub fn from_wire_tag(
        kind_tag: u8,
        source: CanonicalEndpoint<'a>,
        route_resource: u64,
        sink: Option<CanonicalEndpoint<'a>>,
    ) -> Option<Self> {
        match TupleKind::from_wire_tag(kind_tag) {
            Some(kind) => Self::build_inner(kind, source, route_resource, sink),
            None => None,
        }
    }

    /// Materialize the canonical derivation byte sequence in a fixed 292-byte buffer.
    #[must_use]
    #[inline(always)]
    pub fn materialize(self) -> ([u8; MAX_TUPLE_OCTETS], usize) {
        // Built inside the returned tuple, so returning it is a copy of equal size that LLVM
        // elides once inlined: no memcpy of the 292-byte buffer is linked.
        let mut out = ([0u8; MAX_TUPLE_OCTETS], 0usize);
        out.1 = self.write_tuple(&mut out.0);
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

    /// Compute the 32-bit `DataId` by hashing the materialized canonical tuple with SHA-256.
    #[must_use = "use the derived DataId"]
    pub fn derive_id(self) -> DataId {
        let tuple = self.materialize();
        let slice: &[u8] = &tuple.0;
        match slice.get(..tuple.1) {
            Some(octets) => DataId::from_digest(&sha256(octets)),
            None => DataId::new(0),
        }
    }
}
