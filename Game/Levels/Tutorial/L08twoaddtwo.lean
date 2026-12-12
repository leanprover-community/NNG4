import Game.Metadata
import Game.MyNat.Addition
import Game.Levels.Tutorial.L07add_succ

World "Tutorial"
Level 8
Title "2+2=4"

TheoremTab "012"

namespace MyNat

Introduction
" Good luck!

  One last hint. If `h : X = Y` then `rw [h]` will change *all* `X`s into `Y`s.
  If you only want to change one of them, say the 3rd one, then use
  `nth_rw 3 [h]`.
"

/-- $2+2=4$. -/
Statement : (2 : ℕ) + 2 = 4 := by
  Hint (hidden := true) "`nth_rw 2 [two_eq_succ_one]` is I think quicker than `rw [two_eq_succ_one]`."
  nth_rw 2 [two_eq_succ_one]
  Hint (hidden := true) "Now you can `rw [add_succ]`"
  rw [add_succ]
  rw [one_eq_succ_zero]
  rw [add_succ]
  rw [add_zero]
  rw [four_eq_succ_three]
  rw [three_eq_succ_two]
  rfl

Conclusion
"
Here is an example proof of 2+2=4 showing off various techniques.

```lean
nth_rw 2 [two_eq_succ_one] -- only change the second `2` to `succ 1`.
rw [add_succ]
rw [one_eq_succ_zero]
rw [add_succ, add_zero] -- two rewrites at once
rw [← three_eq_succ_two] -- change `succ 2` to `3`
rw [← four_eq_succ_three]
rfl
```

Optional extra: you can run this proof yourself. Switch the game's mask to \"Raw code\"
by clicking the `>_` button. Now cut and paste your proof somewhere else if you
want to save if, and paste the above proof in instead. Then switch back to
\"Typewriter\" and look at the stages of this proof.

You have finished tutorial world!
Click \"Home\" to go back to the
overworld, and select Addition World, where you will learn
about the `induction` tactic.
"
