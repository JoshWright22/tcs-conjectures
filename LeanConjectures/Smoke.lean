import Mathlib.Data.Nat.Prime.Basic

/-! Smoke test: the toolchain and Mathlib cache work. -/

theorem smoke : Nat.Prime 7 := by decide

#print axioms smoke
