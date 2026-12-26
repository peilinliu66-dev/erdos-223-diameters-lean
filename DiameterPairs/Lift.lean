import ErdosProblems.Erdos223.Basic

/-!
# Making all almost-complete neighbourhoods exact

For fixed x the unit-distance test on a point q is linear on the lifted
vector (q, ‖q‖², 1). Hence at most d+2 tests suffice, even when the set of
vertices whose neighbourhoods must be made exact is arbitrarily large.
-/

open scoped RealInnerProductSpace

namespace Erdos223.CarrierOdd

noncomputable section

variable {d : ℕ}

private def paraboloid (q : Point d) : Point d × ℝ × ℝ := (q, ‖q‖ ^ 2, 1)

private def unitSection (x : Point d) : Submodule ℝ (Point d × ℝ × ℝ) where
  carrier := {w | w.2.1 + w.2.2 * (‖x‖ ^ 2 - 1) - 2 * ⟪x, w.1⟫ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, inner_add_right] at *
    linarith
  smul_mem' := by
    intro r a ha
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      real_inner_smul_right] at *
    linear_combination r * ha

private lemma mem_unitSection (q x : Point d) :
    paraboloid q ∈ unitSection x ↔ dist q x = 1 := by
  change ‖q‖ ^ 2 + 1 * (‖x‖ ^ 2 - 1) - 2 * ⟪x, q⟫ = 0 ↔ _
  rw [dist_comm, dist_eq_norm]
  constructor
  · intro h
    nlinarith [norm_sub_sq_real x q, norm_nonneg (x - q)]
  · intro h
    have hsq := norm_sub_sq_real x q
    rw [h] at hsq
    linarith

/-- A common core of a finite part, complete to every vertex missing
at most L members of the part. The loss is at most (d+2)L. -/
theorem common_core {A : Finset (Point d)} (D : Finset ↥A) (L : ℕ) :
    ∃ C ⊆ D, D.card ≤ C.card + (d+2)*L ∧
      ∀ q : ↥A, (D.filter fun x => ¬ (diameterGraph A).Adj q x).card ≤ L →
        ∀ x ∈ C, (diameterGraph A).Adj q x := by
  classical
  let miss (q : ↥A) := D.filter fun x => ¬ (diameterGraph A).Adj q x
  let Q := {q : ↥A // (miss q).card ≤ L}
  let v : Q → Point d × ℝ × ℝ := fun q => paraboloid q.val.val
  obtain ⟨κ, a, ha, hspan, hlin⟩ := exists_linearIndependent' ℝ v
  let : Fintype κ := Fintype.ofInjective a ha
  have hdim : Fintype.card κ ≤ d+2 := by
    simpa [Point, Module.finrank_prod, Module.finrank_self, Nat.add_assoc] using
      hlin.fintype_card_le_finrank
  let E := Finset.univ.biUnion fun i : κ => miss (a i).val
  have hE : E.card ≤ (d+2)*L := by
    calc
      E.card ≤ ∑ i : κ, (miss (a i).val).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : κ, L := Finset.sum_le_sum fun i _ => (a i).property
      _ = Fintype.card κ * L := by simp
      _ ≤ _ := Nat.mul_le_mul_right L hdim
  refine ⟨D \ E, Finset.sdiff_subset, Finset.card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left hE _), ?_⟩
  intro q hq x hx
  obtain ⟨hxD, hxE⟩ := Finset.mem_sdiff.mp hx
  have hker : Submodule.span ℝ (Set.range v) ≤ unitSection x.val := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply (mem_unitSection (a i).val.val x.val).mpr
    by_contra h
    exact hxE (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hxD, h⟩⟩)
  apply (mem_unitSection q.val x.val).mp
  exact hker (Submodule.subset_span (Set.mem_range_self (f := v) (⟨q, hq⟩ : Q)))

end

end Erdos223.CarrierOdd
