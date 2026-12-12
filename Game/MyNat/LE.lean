module

public import Game.MyNat.Multiplication

@[expose] public section

namespace MyNat

def le (a b : ℕ) := ∃ (c : ℕ), b = a + c

/-

Another choice would have been to define `MyNat.le` recursively, like `Nat.le` is
defined in core:

```
protected inductive Nat.le (n : Nat) : Nat → Prop
  /-- Less-equal is reflexive: `n ≤ n` -/
  | refl     : Nat.le n n
  /-- If `n ≤ m`, then `n ≤ m + 1`. -/
  | step {m} : Nat.le n m → Nat.le n (succ m)
```

Yet another option would be the definition I tried in Exercise 9 of the 2017 prototype version
of the game (see https://xenaproject.wordpress.com/2017/10/31/building-the-non-negative-integers-from-scratch/).

I ultimately didn't choose these options because tests showed
that mathematicians found building the basic API a lot more confusing than
with the existence definition.
-/

/--
`a ≤ b` on `ℕ` is notation for `∃ (c : ℕ), b = a + c`
-/
infix:50 (name := myNatLE) (priority := high) unicode(" ≤ ", " <= ") => MyNat.le

macro_rules (kind := myNatLE) | `($x ≤ $y) => `(binrel% MyNat.le $x $y)

end MyNat
