import Mathlib

/-! The corrected value in dimension seven, stated by Tyler Wildberger
in Erdos223Proofs/SevenDisproof.lean (19 December 2026).
The proof of exactness is the subject of this development. -/
namespace Erdos223

def sevenValue (n : ℕ) : ℕ :=
  (n + 1)^2 / 3 + (if n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 then 1 else 0)

end Erdos223
