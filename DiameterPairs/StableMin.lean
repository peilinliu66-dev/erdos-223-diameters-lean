import DiameterPairs.Minimum
import ErdosProblems.Erdos223.Asymptotic
import ErdosProblems.Erdos223.Stability

/-!
# Stability and the minimum-degree reduction in odd dimensions

A violation of a proposed formula above the Turán number already
lies in the density range for stability. Apply the stable-case result
at the discrete derivative threshold, then use vertex deletion.
-/

namespace Erdos223
open Filter

private lemma turan_three_bound (n : ℕ) : turanNumber 3 n ≤ n^2 / 3 := by
  rw [turanNumber_eq]
  have hr : n % 3 ≤ 2 := by omega
  have hs := Nat.pow_le_pow_left (Nat.mod_le n 3) 2
  generalize n % 3 = r at hr hs ⊢
  interval_cases r <;> norm_num <;> omega

/-- The common-axis estimate is dominated by the shifted-circle formula. -/
theorem seven_weak_le (n : ℕ) (hn : 18 ≤ n) :
    turanNumber 3 n + ceilQuot n 3 + (3-1) ≤ sevenValue n := by
  have := turan_three_bound n
  unfold sevenValue ceilQuot
  rw [show (n+1)^2 = n^2 + 2*n + 1 by ring]
  split_ifs <;> omega

theorem turan_le_seven (n : ℕ) : turanNumber 3 n ≤ sevenValue n := by
  have := turan_three_bound n
  unfold sevenValue
  rw [show (n+1)^2 = n^2 + 2*n + 1 by ring]
  omega

/-- To prove an eventual upper bound above the Turán count, it suffices
to treat stable configurations with large minimum degree. -/
theorem eventually_upper_of_stable_min (p : ℕ) (hp : 2 ≤ p) (ε : ℝ) (heps : 0 < ε)
    (F : ℕ → ℕ) (hF : ∀ n, turanNumber p n ≤ F n)
    (hstep : ∀ n, 2 ≤ n → n ≤ (F n - F (n-1)) + n / p + 3)
    (h : ∀ᶠ n in atTop, ∀ A : Finset (Point (2*p+1)), A.card = n →
      IsDiameterOne A → Stability.StablePartition (diameterGraph A) p ε →
      (∀ v, n ≤ (diameterGraph A).degree v + n / p + 3) → diameterPairCount A ≤ F n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f (2*p+1) n ≤ F n := by
  have pos : ∀ᶠ n in atTop, F n > 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have step := turanNumber_succ_formula (p := p) (by omega) (n-1)
    rw [show n-1+1 = n by omega] at step
    have small := Nat.div_lt_self (show 0 < n-1 by omega) (show 1 < p by omega)
    have := hF n
    omega
  apply eventually_upper_of_min (by omega) F pos
  obtain ⟨δ, hδ, stable⟩ :=
    Stability.eventually_exists_stablePartition_completeEquipartite_free p hp heps
  have ratio := turanGraph_edge_count_ratio_tendsto p (by omega)
  have near : ∀ᶠ n in atTop,
      ((p : ℝ) - 1) / (2 * p) - δ < (turanNumber p n : ℝ) / (n : ℝ)^2 :=
    ratio.eventually (Ioi_mem_nhds (sub_lt_self _ hδ))
  filter_upwards [stable, near, h, eventually_ge_atTop 2] with n partition close bound hn
  intro A card diam bad large
  have free := diameterGraph_completeEquipartiteGraph_free (d := 2*p+1) (by omega) A
  rw [show (2*p+1)/2 = p by omega] at free
  have dense : (((p : ℝ) - 1) / (2*p) - δ) * (n : ℝ)^2 ≤
      ((diameterGraph A).edgeFinset.card : ℝ) := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have low := (lt_div_iff₀ (sq_pos_of_pos hnR)).mp close
    apply low.le.trans
    change (turanNumber p n : ℝ) ≤ (diameterPairCount A : ℝ)
    exact_mod_cast (hF n).trans bad.le
  obtain ⟨P⟩ := partition ↥A (by simp [card]) (diameterGraph A) free dense
  apply bad.not_ge (bound A card diam P ?_)
  intro v
  have := large v
  have step := hstep n hn
  omega

end Erdos223
