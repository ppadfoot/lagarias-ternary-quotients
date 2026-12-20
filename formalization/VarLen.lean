import Coding

namespace Cantor.Walk

/-- Total digit length of the first n return words of an address. -/
def len (a b : Nat) (t : Nat → Bool) : Nat → Nat
 | 0 => 0
 | n+1 => len a b t n + if t n then a else b

end Cantor.Walk
