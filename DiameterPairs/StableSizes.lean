import ErdosProblems.Erdos223.CarrierOddStableShape

namespace Erdos223.CarrierOdd

open Filter

/-- One error budget controls the balance error and all the missing
cross-neighborhoods. Choose ε small enough that the room needed in every
fiber, plus that budget, fits into the average fiber size. -/
theorem stable_sizes (p : ℕ) (hp : 3 ≤ p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (A : Finset (Point (2 * p + 1))), A.card = n →
      ∀ P : Stability.StablePartition (diameterGraph A) p ε,
      ∃ B : ℕ, 1 ≤ B ∧
        (∀ i, n / p ≤ (Stability.retainedFiber P.color P.exceptional i).card + B) ∧
        (∀ i, (2 * p + 1 + 2) * ((6 * p + 1) * B + 6) + ((6 * p) * B + 3) ≤
          (Stability.retainedFiber P.color P.exceptional i).card) ∧
        (∀ i j, i ≠ j → ∀ x ∈ Stability.retainedFiber P.color P.exceptional i,
          ((Stability.retainedFiber P.color P.exceptional j).filter
            fun y => ¬ (diameterGraph A).Adj x y).card ≤ B) := by
  have pp : 0 < p := by omega
  let K := (2 * p + 1 + 2) * (6 * p + 1 + 6) + (6 * p + 3)
  let D := 2 * (K + 1) * p
  have hD : 0 < (D : ℝ) := by dsimp [D]; positivity
  let ε : ℝ := 1 / D
  have he : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, he, ?_⟩
  filter_upwards [eventually_ge_atTop D] with n hn
  let B := ⌈ε * (n : ℝ)⌉₊
  have hn' : 1 ≤ ε * (n : ℝ) := by
    rw [show ε * (n : ℝ) = (n : ℝ) / D by dsimp [ε]; ring]
    exact (one_le_div hD).mpr (by exact_mod_cast hn)
  have hceil : ε * (n : ℝ) ≤ (B : ℝ) := Nat.le_ceil _
  have hB : 1 ≤ B := by exact_mod_cast hn'.trans hceil
  have room : (K + 1) * B ≤ n / p := by
    have hB' : (B : ℝ) < ε * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have bound : (B : ℝ) * D ≤ 2 * (n : ℝ) := by
      rw [← le_div_iff₀ hD, show 2 * (n : ℝ) / D = 2 * (ε * (n : ℝ)) by dsimp [ε]; ring]
      linarith
    have hBD : B * D ≤ 2 * n := by exact_mod_cast bound
    rw [show B * D = 2 * ((K + 1) * B * p) by dsimp [D]; ring] at hBD
    exact (Nat.le_div_iff_mul_le pp).mpr (by omega)
  intro A hA P
  have balance (i : Fin p) :
      n / p ≤ (Stability.retainedFiber P.color P.exceptional i).card + B := by
    have lower : -(ε * (n : ℝ)) <
        ((Stability.retainedFiber P.color P.exceptional i).card : ℝ) - (n : ℝ) / p := by
      simpa only [Fintype.card_coe, hA] using (abs_lt.mp (P.balanced i)).1
    have hdiv : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := by
      apply (le_div_iff₀ (by exact_mod_cast pp : 0 < (p : ℝ))).mpr
      exact_mod_cast Nat.div_mul_le_self n p
    have bound : ((n / p : ℕ) : ℝ) ≤
        ((Stability.retainedFiber P.color P.exceptional i).card : ℝ) + B := by linarith
    exact_mod_cast bound
  refine ⟨B, hB, balance, ?_, ?_⟩
  · intro i
    have need : (2 * p + 1 + 2) * ((6 * p + 1) * B + 6) + ((6 * p) * B + 3) ≤
        K * B := by
      dsimp only [K]
      conv_rhs => rw [Nat.add_mul, Nat.mul_assoc]
      apply Nat.add_le_add (Nat.mul_le_mul_left _ ?_) ?_
      · rw [Nat.add_mul (6 * p + 1) 6]
        omega
      · rw [Nat.add_mul (6 * p) 3]
        omega
    have := balance i
    rw [Nat.add_mul, one_mul] at room
    omega
  · intro i j hij x hx
    simpa only [Fintype.card_coe, hA, B] using
      stable_bad_in_foreign_fiber_le (diameterGraph A) P he.le hij hx

end Erdos223.CarrierOdd
