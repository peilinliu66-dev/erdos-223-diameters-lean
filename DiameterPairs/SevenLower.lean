import DiameterPairs.SevenLowerGeometry
import DiameterPairs.SevenArith

namespace Erdos223

/-- Select two odd outer polygons. In the residue classes where the
optimal triple is unbalanced, the absence of an even-polygon deduction
compensates for the missing cross edge. -/
theorem seven_lower_of_eighteen (n : ℕ) (hn : 18 ≤ n) : sevenValue n ≤ f 7 n := by
  obtain ⟨a, b, c, ha, hb, hc, oddA, oddB, size, value⟩ := seven_sizes n hn
  have lower := SevenLower.three_circle_lower ha hb (show 2 ≤ c by omega)
  have hA : a % 2 ≠ 0 := by obtain ⟨k, hk⟩ := oddA; omega
  have hB : b % 2 ≠ 0 := by obtain ⟨k, hk⟩ := oddB; omega
  rw [cyclicDiameterAllowance, if_neg hA, cyclicDiameterAllowance, if_neg hB, size, value] at lower
  exact lower

/-- The corrected seven-dimensional lower bound, with threshold 18. -/
theorem seven_lower : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → sevenValue n ≤ f 7 n :=
  ⟨18, seven_lower_of_eighteen⟩

end Erdos223
