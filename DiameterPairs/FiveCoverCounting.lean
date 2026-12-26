import DiameterPairs.FiveCoverGeometry

/-!
# Counting neighbours in the two retained fibres

All cardinality inequalities below are scaled by 100. The stable fibres
have at least 49 percent of the points each. Every retained point has
at least 48 percent of the points as neighbours in the other fibre.
-/

namespace Erdos223.FiveCover

open FiveWeakCarrier Stability

noncomputable section

variable {A : Finset (Point 5)}

def HighDegree (A : Finset (Point 5)) : Prop :=
  ∀ q ∈ A, 49 * A.card ≤ 100 * (near A q).card

private def forget (A : Finset (Point 5)) : {x // x ∈ A} ↪ Point 5 :=
  ⟨Subtype.val, Subtype.val_injective⟩

theorem highDegree_of_min
    (hmin : ∀ v, (49 / 100 : ℝ) * A.card ≤ ((diameterGraph A).degree v : ℝ)) :
    HighDegree A := by
  intro q hq
  let v : {x // x ∈ A} := ⟨q, hq⟩
  have hu : ((diameterGraph A).neighborFinset v).map (forget A) ⊆ near A q := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
    exact mem_near.mpr ⟨w.property, (SimpleGraph.mem_neighborFinset _ _ _).mp hw⟩
  have hu' := Finset.card_le_card hu
  rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hu'
  refine le_trans ?_ (Nat.mul_le_mul_left 100 hu')
  exact_mod_cast (show (49 : ℝ) * A.card ≤ 100 * ((diameterGraph A).degree v : ℝ)
    by linarith [hmin v])

def fiber (P : StablePartition (diameterGraph A) 2 (1 / 100)) (i : Fin 2) :
    Finset (Point 5) :=
  (retainedFiber P.color P.exceptional i).map (forget A)

variable (P : StablePartition (diameterGraph A) 2 (1 / 100))

theorem fiber_subset (i : Fin 2) : fiber P i ⊆ A := by
  intro x hx
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
  exact v.property

theorem fiber_disjoint {i j : Fin 2} (hij : i ≠ j) :
    Disjoint (fiber P i) (fiber P j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨w, hw, h⟩ := Finset.mem_map.mp hy
  have hev : w = v := (forget A).injective h
  subst w
  exact hij (((mem_retainedFiber _ _ _ _).mp hv).1.symm.trans
    ((mem_retainedFiber _ _ _ _).mp hw).1)

theorem large_fiber (i : Fin 2) :
    49 * A.card ≤ 100 * (fiber P i).card := by
  unfold fiber
  rw [Finset.card_map]
  have hb := (abs_lt.mp (P.balanced i)).1
  norm_num at hb
  exact_mod_cast (show (49 : ℝ) * A.card ≤
    100 * ((retainedFiber P.color P.exceptional i).card : ℝ) by linarith)

theorem large_cross {i j : Fin 2} (hij : i ≠ j) {q : Point 5} (hq : q ∈ fiber P i) :
    48 * A.card ≤ 100 * (near (fiber P j) q).card := by
  classical
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hq
  let B := retainedCrossNonneighbors (diameterGraph A) P.color P.exceptional v
  have hbad : 100 * B.card ≤ A.card := by
    have hb := P.crossNonneighbors_small i v hv
    norm_num at hb
    change (B.card : ℝ) < _ at hb
    exact_mod_cast (show (100 : ℝ) * B.card ≤ A.card by linarith)
  have hsub : fiber P j ⊆ near (fiber P j) (forget A v) ∪ B.map (forget A) := by
    intro y hy
    by_cases h : dist (forget A v) y = 1
    · exact Finset.mem_union_left _ (mem_near.mpr ⟨hy, h⟩)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hcw, hwne⟩ := (mem_retainedFiber _ _ _ _).mp hw
    have hcv := ((mem_retainedFiber _ _ _ _).mp hv).1
    have hc : P.color v ≠ P.color w := by rwa [hcv, hcw]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨w,
      (mem_retainedCrossNonneighbors _ _ _ _ _).mpr ⟨hwne, hc, h⟩, rfl⟩)
  have hlen := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_map] at hlen
  have hf := large_fiber P j
  omega

theorem near_count {X Y : Finset (Point 5)} (hX : X ⊆ A) (hY : Y ⊆ A)
    (hdis : Disjoint X Y) (q : Point 5) :
    (near A q).card + (X.card + Y.card) ≤
      A.card + ((near X q).card + (near Y q).card) := by
  classical
  have h1 : near A q ∪ (X ∪ Y) ⊆ A :=
    Finset.union_subset (near_subset A q) (Finset.union_subset hX hY)
  have h2 : near A q ∩ (X ∪ Y) ⊆ near X q ∪ near Y q := by
    intro x hx
    obtain ⟨ha, hxy⟩ := Finset.mem_inter.mp hx
    have hd := (mem_near.mp ha).2
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hxy).imp
      (fun h => mem_near.mpr ⟨h, hd⟩) (fun h => mem_near.mpr ⟨h, hd⟩))
  rw [← Finset.card_union_of_disjoint hdis, ← Finset.card_union_add_card_inter]
  exact Nat.add_le_add (Finset.card_le_card h1)
    ((Finset.card_le_card h2).trans (Finset.card_union_le _ _))

/-- An arbitrary vertex has at least a fifth of the entire set as neighbours
in one retained fibre. -/
theorem large_side (hdeg : HighDegree A) {q : Point 5} (hq : q ∈ A) :
    20 * A.card ≤ 100 * (near (fiber P 0) q).card ∨
    20 * A.card ≤ 100 * (near (fiber P 1) q).card := by
  have hle := near_count (fiber_subset P 0) (fiber_subset P 1)
    (fiber_disjoint P (by decide : (0 : Fin 2) ≠ 1)) q
  have h0 := large_fiber P 0
  have h1 := large_fiber P 1
  have hd := hdeg q hq
  omega

/-- The large cross-unit sets cover even the original exceptional vertices. -/
theorem cover_of_large_sets (hn : 100 ≤ A.card) (hdeg : HighDegree A)
    {X Y : Finset (Point 5)} (hX : X ⊆ A) (hY : Y ⊆ A)
    (hdis : Disjoint X Y)
    (hcX : 20 * A.card ≤ 100 * X.card) (hcY : 48 * A.card ≤ 100 * Y.card)
    (hpX : Planar X) (hpY : Planar Y)
    (hxy : ∀ x ∈ X, ∀ y ∈ Y, dist x y = 1) :
    ∃ D : Carrier, ∀ q ∈ A, q ∈ D.firstSphere ∨ q ∈ D.secondSphere := by
  obtain ⟨D, hD⟩ := reconstruct (by omega : 3 ≤ X.card) (by omega : 3 ≤ Y.card)
    hpX hpY hxy
  refine ⟨D, fun q hq => hD q ?_⟩
  have hd := hdeg q hq
  have hle := near_count hX hY hdis q
  omega

end

end Erdos223.FiveCover
