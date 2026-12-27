/-!
# What happens to a saved view when the code changes

Ids are numbers, as in `Graph.lean`. A place's `row` stands for its position and size, which
these rules never look at.
-/

namespace Venation

structure Place where
  item : Nat
  row : Nat
deriving DecidableEq, Repr

structure View where
  /-- What matched the filters when it was saved. -/
  known : List Nat
  /-- What you've hidden by hand. -/
  hidden : List Nat := []
  places : List Place
deriving DecidableEq, Repr

/-- Where an item's box is. -/
def placeOf (places : List Place) (id : Nat) : Option Nat :=
  (places.find? (·.item == id)).map (·.row)

/-! ## Opening it after a scan -/

structure Opened where
  /-- An item without a place gets a free spot, which the web UI picks. -/
  places : List Place
  new : List Nat
  /-- These stay as faded boxes, in their old places, until you dismiss them. -/
  gone : List Nat
deriving DecidableEq, Repr

/-- `exist` is every item in the graph now, and `matching` those that match the filters. -/
def openView (view : View) (exist matching : List Nat) : Opened where
  places := view.places
  new := matching.filter fun id => !view.known.contains id
  gone := view.known.filter fun id => !exist.contains id

/-- `shown` is every item that has a box now. -/
def saveView (view : View) (matching shown : List Nat) : View where
  known := matching
  hidden := view.hidden
  places := view.places.filter fun place => shown.contains place.item

/-! ## Accepting a rename

One rename can move several ids: the class, its members and the classes inside it. The caller
pairs them up by name.
-/

structure Move where
  old : Nat
  new : Nat
deriving DecidableEq, Repr

/-- Only ids that are gone can move, and no two can end up as one. -/
structure MovesOk (exist : List Nat) (moves : List Move) : Prop where
  gone : ∀ move ∈ moves, move.old ∉ exist
  oldOnce : (moves.map (·.old)).Nodup
  newOnce : (moves.map (·.new)).Nodup
  apart : ∀ move ∈ moves, move.new ∉ moves.map (·.old)

instance (exist : List Nat) (moves : List Move) : Decidable (MovesOk exist moves) :=
  decidable_of_iff
    ((∀ move ∈ moves, move.old ∉ exist) ∧ (moves.map (·.old)).Nodup ∧
      (moves.map (·.new)).Nodup ∧ ∀ move ∈ moves, move.new ∉ moves.map (·.old))
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- An id's new name, or itself if it doesn't move. -/
def moved (moves : List Move) (id : Nat) : Nat :=
  ((moves.find? (·.old == id)).map (·.new)).getD id

/-- Whether an old place is on its way to this id. -/
def isTaken (moves : List Move) (places : List Place) (id : Nat) : Bool :=
  moves.any fun move => move.new == id && (placeOf places move.old).isSome

/-- The old place wins: if the new item already had one, that one goes. -/
def movePlaces (moves : List Move) (places : List Place) : List Place :=
  (places.filter fun place => !isTaken moves places place.item).map fun place =>
    { place with item := moved moves place.item }

/-- Nothing happens if the moves aren't in order. -/
def acceptRename (exist : List Nat) (moves : List Move) (view : View) : Option View :=
  if MovesOk exist moves then
    some {
      known := (view.known.map (moved moves)).eraseDups
      hidden := (view.hidden.map (moved moves)).eraseDups
      places := movePlaces moves view.places }
  else none

/-! ## Suggesting a rename -/

/-- A gone class and a new one, with how many members each has and how many they share. -/
structure Pair where
  old : Nat
  new : Nat
  shared : Nat
  before : Nat
  after : Nat
  /-- The last part of their names is the same. -/
  sameTitle : Bool
deriving DecidableEq, Repr

def Pair.of (pair : Pair) : Nat := max pair.before pair.after

/-- More than half of the members match. -/
def Pair.fits (pair : Pair) : Bool := pair.of < 2 * pair.shared

/-- Which of two pairs to suggest first: the larger share, then the same title, then more
shared members. Ids settle a tie. -/
def Pair.before? (a b : Pair) : Bool :=
  if a.shared * b.of ≠ b.shared * a.of then b.shared * a.of < a.shared * b.of
  else if a.sameTitle ≠ b.sameTitle then a.sameTitle
  else if a.shared ≠ b.shared then b.shared < a.shared
  else if a.old ≠ b.old then a.old < b.old
  else a.new ≤ b.new

/-- Goes down the list and takes each pair whose two classes are both still free. -/
def takeFree : List Pair → List Pair → List Pair
  | taken, [] => taken
  | taken, pair :: rest =>
    if taken.any fun t => t.old == pair.old || t.new == pair.new then takeFree taken rest
    else takeFree (taken ++ [pair]) rest

def suggestRenames (pairs : List Pair) : List Pair :=
  takeFree [] ((pairs.filter (·.fits)).mergeSort Pair.before?)

end Venation
