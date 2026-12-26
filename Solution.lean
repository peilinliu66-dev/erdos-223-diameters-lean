import ErdosProblems.Erdos223.Plane
import ErdosProblems.Erdos223.Space
import DiameterPairs.Exact
import DiameterPairs.Unordered

/-!
# Erdős 223. Diameter pairs in Euclidean space

For n distinct points of diameter exactly one, count the two-element subsets
of diameter one. The main formula is eventual in n, separately for each
fixed dimension. The old formula fails in dimension seven. See
`correctedExactValue`, `sevenValue`, and `erdos_223_original`.

Source question: https://www.erdosproblems.com/223
-/

open Filter

namespace Erdos223

/-- The corrected eventual exact formula, in the unordered-pair model. -/
theorem erdos_223 :
    ∀ d : ℕ, 4 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      extremal d n = correctedExactValue d n := by
  intro d hd
  simpa only [extremal_eq_f] using eventually_corrected d hd

/-- A direct maximum statement, with a witness and a universal upper bound. -/
theorem erdos_223_maximum (d : ℕ) (hd : 4 ≤ d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∃ A : Finset (Point d), A.card = n ∧ Metric.diam (A : Set (Point d)) = 1 ∧
        pairCount A = correctedExactValue d n) ∧
      (∀ A : Finset (Point d), A.card = n → Metric.diam (A : Set (Point d)) = 1 →
        pairCount A ≤ correctedExactValue d n) := by
  obtain ⟨N, hN⟩ := erdos_223 d hd
  refine ⟨max N 2, fun n hn => ?_⟩
  have h : IsGreatest (attainable d n) (correctedExactValue d n) := by
    rw [← hN n (by omega)]
    exact maximum_attained (by omega) (by omega)
  obtain ⟨A, ⟨ha, hb⟩, hc⟩ := h.1
  exact ⟨⟨A, ha, hb, hc⟩, fun B hB hD => h.2 ⟨B, ⟨hB, hD⟩, rfl⟩⟩

theorem erdos_223.variants.planar :
    ∀ n : ℕ, 3 ≤ n → extremal 2 n = n := by
  simpa only [extremal_eq_f] using f_plane

theorem erdos_223.variants.spatial :
    ∀ n : ℕ, 4 ≤ n → extremal 3 n = 2*n-2 := by
  simpa only [extremal_eq_f] using f_space

noncomputable def coefficient (d : ℕ) : ℝ :=
  (((d / 2 : ℕ) : ℝ) - 1) / (2 * ((d / 2 : ℕ) : ℝ))

theorem erdos_223.variants.asymptotic :
    ∀ d : ℕ, 4 ≤ d →
      Tendsto (fun n : ℕ => (extremal d n : ℝ) / (n : ℝ)^2) atTop
        (nhds (coefficient d)) := by
  simpa only [extremal_eq_f, coefficient] using f_ratio_tendsto

/-- The unmodified universal candidate cannot be proved, even with an
arbitrary dimension-dependent threshold. -/
theorem uncorrected_formula_false :
    ¬ (∀ d : ℕ, 4 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → extremal d n = exactValue d n) := by
  intro h
  obtain ⟨N, hN⟩ := h 7 (by decide)
  obtain ⟨n, hn, hlt⟩ := infinitely_often_exactValue_seven_lt_f N
  exact hlt.ne ((hN n hn).symm.trans (extremal_eq_f 7 n))

/-- The original estimation question, the small cases and the corrected
exact formula for all fixed dimensions at least four. -/
theorem erdos_223_original :
    (∀ d n : ℕ, 2 ≤ d → 2 ≤ n → IsGreatest (attainable d n) (extremal d n)) ∧
    extremal 2 2 = 1 ∧ (∀ n : ℕ, 3 ≤ n → extremal 2 n = n) ∧
    extremal 3 2 = 1 ∧ extremal 3 3 = 3 ∧
    (∀ n : ℕ, 4 ≤ n → extremal 3 n = 2*n-2) ∧
    (∀ d : ℕ, 4 ≤ d →
      Tendsto (fun n : ℕ => (extremal d n : ℝ) / (n : ℝ)^2) atTop
        (nhds (coefficient d))) ∧
    (∀ d : ℕ, 4 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      extremal d n = correctedExactValue d n) := by
  exact ⟨fun d n hd hn => maximum_attained (by omega) hn,
    (extremal_eq_f 2 2).trans f_plane_two, erdos_223.variants.planar,
    (extremal_eq_f 3 2).trans (f_two 3 (by decide)),
    (extremal_eq_f 3 3).trans f_space_three, erdos_223.variants.spatial,
    erdos_223.variants.asymptotic, erdos_223⟩

end Erdos223

#print axioms Erdos223.erdos_223
#print axioms Erdos223.erdos_223_maximum
#print axioms Erdos223.erdos_223_original
#print axioms Erdos223.uncorrected_formula_false
