import FormalConjectures.Arxiv.«2602.02349».IntegralBoxUniqueness

/-! Test file for scripts/verify.py (not a result). -/

namespace VerifyTest
open Arxiv.«2602.02349»

-- CLAIM: full Arxiv.«2602.02349».unique_unit_square
theorem unit_square : ∃! d : SideTuple 1 2, IsMinimizer d := by
  unfold ExistsUnique
  decide +kernel

-- CLAIM: partial
theorem unit_cube : ∃! d : SideTuple 1 3, IsMinimizer d := by
  unfold ExistsUnique
  decide +kernel

end VerifyTest
