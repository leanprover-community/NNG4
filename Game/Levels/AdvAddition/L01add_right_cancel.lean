import Game.Levels.Implication
import Game.Levels.Algorithm -- enable additional things from this bonus world

World "AdvAddition"
Level 1
Title "add_right_cancel"

namespace MyNat

TheoremTab "+"

/-- `add_right_cancel a b n` is the theorem that $a+n=b+n \implies a=b.$ -/
TheoremDoc MyNat.add_right_cancel as "add_right_cancel" in "+"

Introduction
"In this world I will mostly leave you on your own.

`add_right_cancel a b n` is the theorem that $a+n=b+n\\implies a=b$.
"

/-- $a+n=b+n\implies a=b$. -/
Statement add_right_cancel (a b n : ℕ) : a + n = b + n → a = b := by
  Hint (hidden := true) "Start with induction on `{n}`."
  induction n with d hd
  intro h
  repeat rw [add_zero] at h
  exact h
  intro h
  repeat rw [add_succ] at h
  apply succ_inj at h
  apply hd at h
  exact h

Conclusion "Nice!"
