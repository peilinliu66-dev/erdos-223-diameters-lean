import DiameterPairs.Defs

/-!
# Integer optimization for three circles in dimension seven

For the upper bound, moving one point from a large part to a small
part forces every maximizing triple of part sizes to be balanced.
For the lower bound we choose two odd outer sizes in every residue
class. This avoids deleting a vertex from a polygon.
-/

namespace Erdos223

private lemma three_cross_bound (x y z : ℤ) :
    3 * (x * y + (x + y) * z) ≤ (x + y + z)^2 := by
  nlinarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

private lemma two_parts_close (x y z : ℕ)
    (h : (x + y + z)^2 / 3 ≤ x * y + (x + y) * z) :
    x ≤ y + 1 ∧ y ≤ x + 1 := by
  have gap : (x + y + z)^2 < 3 * (x * y + (x + y) * z + 1) := by omega
  zify at gap ⊢
  constructor
  · nlinarith only [gap, three_cross_bound ((x : ℤ) - 1) (y + 1) z]
  · nlinarith only [gap, three_cross_bound ((x : ℤ) + 1) (y - 1) z]

/-- The middle part contributes at most one internal pair. A maximal
cross-pair count with two odd outer parts restricts n modulo six. -/
theorem seven_upper_arith (a b c : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hc : 1 ≤ c) :
    a*b + (a+b)*c + a + b + 1 ≤ sevenValue (a+b+c) +
      (if Even a then 1 else 0) + (if Even b then 1 else 0) := by
  rw [show a*b + (a+b)*c + a + b + 1 = a*b + (a+b)*(c+1) + 1 by ring,
    sevenValue, Nat.add_assoc (a+b) c 1]
  have bound : 3 * (a*b + (a+b)*(c+1)) ≤ (a+b+(c+1))^2 := by
    zify
    exact three_cross_bound _ _ _
  by_contra! bad
  have best : (a+b+(c+1))^2 / 3 ≤ a*b + (a+b)*(c+1) := by omega
  have ab := two_parts_close a b (c+1) best
  have ac : a ≤ (c+1)+1 ∧ c+1 ≤ a+1 := by
    apply two_parts_close a (c+1) b
    rw [show a+(c+1)+b = a+b+(c+1) by omega,
      show a*(c+1)+(a+(c+1))*b = a*b+(a+b)*(c+1) by ring]
    exact best
  simp only [Nat.even_iff] at bad
  split_ifs at bad <;> omega

/-- With n = 6k + 18 + r, one can take a = b = 2k+7 for r ≤ 4.
For r = 5 increase b by two. Both outer sizes are always odd. -/
theorem seven_sizes (n : ℕ) (hn : 18 ≤ n) :
    ∃ a b c : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ Odd a ∧ Odd b ∧
      a+b+c = n ∧ a*b+(a+b)*c+a+b+1 = sevenValue n := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r ≤ 5 ∧ n = 6*k + 18 + r :=
    ⟨n/6-3, n%6, by omega, by omega⟩
  refine ⟨2*k+7, if r=5 then 2*k+9 else 2*k+7, if r=5 then 2*k+7 else 2*k+4+r,
    by omega, ?_, ?_, ⟨k+3, by omega⟩, ?_, ?_, ?_⟩
  · split <;> omega
  · split <;> omega
  · split
    · exact ⟨k+4, by omega⟩
    · exact ⟨k+3, by omega⟩
  · split <;> omega
  · have rem : (6*k+18+r) % 6 = r := by omega
    rw [sevenValue, rem]
    interval_cases r <;> norm_num <;> ring_nf <;> omega

end Erdos223
