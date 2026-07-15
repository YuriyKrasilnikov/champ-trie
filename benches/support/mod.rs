#![allow(dead_code)]

use std::hash::{Hash, Hasher};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CollidingKey {
    pub id: u64,
}

impl CollidingKey {
    pub const fn new(id: u64) -> Self {
        Self { id }
    }
}

impl Hash for CollidingKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        0_u64.hash(state);
    }
}

pub fn usize_to_u64(value: usize) -> u64 {
    u64::try_from(value).expect("benchmark size fits u64")
}

pub const fn mix(mut value: u64) -> u64 {
    value = value.wrapping_add(0x9E37_79B9_7F4A_7C15);
    value = (value ^ (value >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    value ^ (value >> 31)
}

pub fn unique_entries(len: usize) -> Vec<(u64, u64)> {
    (0..len)
        .map(|index| {
            let key = usize_to_u64(index);
            (key, mix(key))
        })
        .collect()
}

pub fn duplicate_entries(len: usize) -> Vec<(u64, u64)> {
    let key_count = len.div_ceil(4).max(1);
    (0..len)
        .map(|index| {
            let key = usize_to_u64(index % key_count);
            (key, mix(usize_to_u64(index)))
        })
        .collect()
}

pub fn disjoint_entries(base_len: usize, len: usize) -> Vec<(u64, u64)> {
    (0..len)
        .map(|offset| {
            let key = usize_to_u64(base_len + offset);
            (key, mix(key))
        })
        .collect()
}

pub fn overlapping_entries(len: usize) -> Vec<(u64, u64)> {
    (0..len)
        .map(|index| {
            let key = usize_to_u64(index);
            (key, mix(key).wrapping_add(1))
        })
        .collect()
}

pub fn colliding_entries(len: usize) -> Vec<(CollidingKey, u64)> {
    (0..len)
        .map(|index| {
            let id = usize_to_u64(index);
            (CollidingKey::new(id), mix(id))
        })
        .collect()
}
