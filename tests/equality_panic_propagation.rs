//! A panic raised by a stored value's own `Eq` propagates to the caller of
//! `==` instead of being absorbed, and reading the map to compare it never
//! leaves the map itself changed.

use std::cell::RefCell;
use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::rc::Rc;

use champ_trie::ChampMap;

/// A value whose `Eq` and `Hash` read through a shared, dynamically checked
/// borrow: holding a conflicting borrow elsewhere while one of the two runs
/// turns that read into a panic raised by this type, not by the map.
#[derive(Clone)]
struct BorrowChecked(Rc<RefCell<u64>>);

impl PartialEq for BorrowChecked {
    fn eq(&self, other: &Self) -> bool {
        *self.0.borrow() == *other.0.borrow()
    }
}

impl Eq for BorrowChecked {}

impl Hash for BorrowChecked {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.borrow().hash(state);
    }
}

#[test]
fn value_eq_panic_propagates_and_leaves_the_map_unchanged() {
    let cell = Rc::new(RefCell::new(10_u64));
    let mut map: ChampMap<u64, BorrowChecked> = ChampMap::new();
    map.insert(1, BorrowChecked(Rc::clone(&cell)));

    let len_before = map.len();
    let adhash_before = map.adhash();

    let guard = cell.borrow_mut();
    let outcome = catch_unwind(AssertUnwindSafe(|| map == map));
    drop(guard);

    assert!(outcome.is_err());

    // The map is unchanged by the panicking comparison.
    assert_eq!(map.len(), len_before);
    assert_eq!(map.adhash(), adhash_before);
    assert_eq!(*map.get(&1).unwrap().0.borrow(), 10);

    // The map stays usable for further reads and writes.
    map.insert(2, BorrowChecked(Rc::new(RefCell::new(20))));
    assert_eq!(map.len(), 2);
    assert_eq!(*map.get(&2).unwrap().0.borrow(), 20);
}
