import Suite.Transactions
set_option autoImplicit false
namespace Suite

/- Python emits ordered named fields, list delimiters and tagged scalars.
   The binary constructor is a pair, not a SQL binary operator. A SQL node
   can be encoded as (tag, [(attribute, subtree), ...]). A right-associated
   spine encodes a list. Neither object ids nor pretty-printed SQL are keys. -/
inductive Tree where
  | tip (a : Atom)
  | pair (left right : Tree)
  deriving Repr, DecidableEq
abbrev Mark := Option Atom
def encode : Tree → List Mark
  | .tip a => [some a]
  | .pair x y => none :: (encode x ++ encode y)
def height : Tree → Nat
  | .tip _ => 1
  | .pair x y => 1 + max (height x) (height y)
def parseTree : Nat → List Mark → Option (Tree × List Mark)
  | 0, _ => none
  | _+1, [] => none
  | _+1, some a::tail => some (.tip a,tail)
  | n+1, none::tail => do
    let (l,u) ← parseTree n tail
    let (r,v) ← parseTree n u
    return (.pair l r,v)

def leaf (a : Atom) : Atom := ⟨"leaf:" ++ a.tag,a.fields⟩
def fork : Atom := ⟨"pair",[]⟩
def image : Tree → Image
  | .tip a => fun path => if path.isEmpty then some (leaf a) else none
  | .pair l r => fun path =>
    match path with
    | [] => some fork
    | "0"::p => image l p
    | "1"::p => image r p
    | _ => none
def paths : Tree → List Addr
  | .tip _ => [[]]
  | .pair l r => [] :: ((paths l).map ("0" :: ·) ++ (paths r).map ("1" :: ·))
def diff (x y : Tree) := delta (image x) (image y) (paths x ++ paths y)
def matchesTree (x y : Tree) (xs : Script) :=
  valid (image x) xs &&
  (paths x ++ paths y ++ slots xs).all (fun p => applyAll (image x) xs p == image y p)

structure CodecTargets : Prop where
  nonempty : ∀ t, encode t ≠ []
  size : ∀ t, height t ≤ (encode t).length
  roundTrip : ∀ t n tail, height t ≤ n → parseTree n (encode t ++ tail) = some (t,tail)
  noInvention : ∀ n input t tail, parseTree n input = some (t,tail) →
    input = encode t ++ tail ∧ height t ≤ n
  canonical : ∀ n input t tail, parseTree n input = some (t,tail) ↔
    input = encode t ++ tail ∧ height t ≤ n
  unique : ∀ x y a b, encode x ++ a = encode y ++ b → x = y ∧ a = b
  injective : Function.Injective encode
  depthFailure : ∀ t n tail, n < height t → parseTree n (encode t ++ tail) = none
  addresses : ∀ t p, p ∈ paths t ↔ (image t p).isSome
  noAlias : ∀ t, (paths t).Nodup
  extensional : Function.Injective image
  exactDiff : ∀ x y p, p ∈ slots (diff x y) ↔ image x p ≠ image y p
  replay : ∀ x y, patch (image x) (diff x y) = some (image y)
  finiteCheck : ∀ x y xs, matchesTree x y xs = true ↔ Represents (image x) (image y) xs
  noGhost : ∀ x y xs, matchesTree x y xs = true → xs.Perm (diff x y)
  roundTripEdit : ∀ x y z xs, matchesTree x y xs = true → matchesTree x z xs = true → y = z
  net : ∀ a b c, (squash (image a) (diff a b) (diff b c)).Perm (diff a c)
  pairLocal : ∀ x y z p, p ∈ slots (diff (.pair x z) (.pair y z)) ↔
    ∃ q ∈ slots (diff x y), p = "0"::q
end Suite
