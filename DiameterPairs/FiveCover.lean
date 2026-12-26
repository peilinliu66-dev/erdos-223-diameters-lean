import DiameterPairs.FiveCoverCounting
import DiameterPairs.FiveCount

/-!
# From a stable partition to a full five-dimensional carrier

If a vertex lies off the initial carrier, it sees a large planar set in
one fibre. Some neighbour in that set is off the corresponding circle.
Its neighbours in the opposite fibre give a second large planar set.
All cross distances between the two sets are one. Reconstructing the
carrier from them includes every vertex, including the exceptional ones.
-/

namespace Erdos223

open FiveWeakCarrier Stability

namespace FiveCover

variable {A : Finset (Point 5)}

private theorem repair_side (hn : 100 ≤ A.card) (hdeg : HighDegree A)
    (P : StablePartition (diameterGraph A) 2 (1 / 100))
    {i j : Fin 2} (hij : i ≠ j) (q : Point 5) (T : Set (Point 5))
    (hc : 20 * A.card ≤ 100 * (near (fiber P i) q).card)
    (hp : Planar (near (fiber P i) q))
    (hfew : ∀ B : Finset (Point 5), (∀ x ∈ B, x ∈ T) → (near B q).card ≤ 2)
    (hother : ∀ x ∈ fiber P i, x ∉ T →
      Planar (near (fiber P j) x) ∧
      ∀ z ∈ fiber P i, ∀ y ∈ near (fiber P j) x, dist z y = 1) :
    ∃ D : Carrier, ∀ u ∈ A, u ∈ D.firstSphere ∨ u ∈ D.secondSphere := by
  have hex : ∃ x ∈ near (fiber P i) q, x ∉ T := by
    by_contra! h
    have hle := hfew _ h
    have heq : near (near (fiber P i) q) q = near (fiber P i) q := by
      ext z
      simp
    rw [heq] at hle
    omega
  obtain ⟨x, hx, hxt⟩ := hex
  have hxi := (mem_near.mp hx).1
  obtain ⟨hp', hcross⟩ := hother x hxi hxt
  have hs := near_subset (fiber P i) q
  have ht := near_subset (fiber P j) x
  exact cover_of_large_sets hn hdeg (hs.trans (fiber_subset P i)) (ht.trans (fiber_subset P j))
    ((fiber_disjoint P hij).mono hs ht) hc (large_cross P hij hxi) hp hp'
    (fun z hz => hcross z (hs hz))

/-- A weak carrier for the whole configuration. The diameter assumption
is needed only for the subsequent count on the carrier. -/
theorem full_carrier (hn : 100 ≤ A.card)
    (P : StablePartition (diameterGraph A) 2 (1 / 100)) (hdeg : HighDegree A) :
    ∃ C : Carrier, ∀ x ∈ A, x ∈ C.firstSphere ∨ x ∈ C.secondSphere := by
  have hnr : (100 : ℝ) ≤ A.card := by exact_mod_cast hn
  obtain ⟨C, h0, h1⟩ :=
    exists_carrier_of_stablePartition_retained_core_of_real_bound P (by norm_num) (by linarith)
  by_cases hall : ∀ x ∈ A, x ∈ C.firstSphere ∨ x ∈ C.secondSphere
  · exact ⟨C, hall⟩
  push Not at hall
  obtain ⟨q, hq, hq0, hq1⟩ := hall

  have hF : ∀ x ∈ fiber P 0, x ∈ C.firstSphere := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact h0 v hv
  have hS : ∀ x ∈ fiber P 1, x ∈ C.secondSphere := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact h1 v hv
  rcases large_side P hdeg hq with h | h
  · refine repair_side hn hdeg P (by decide : (0 : Fin 2) ≠ 1) q C.firstCircle h ?_ ?_ ?_
    · exact C.unitNeighbors_firstSphere_finrank_le_two _
        (fun x hx => hF x (mem_near.mp hx).1) q
        (fun he => hq1 (C.secondCircle_subset_secondSphere he))
        (fun _ hx => (mem_near.mp hx).2)
    · exact fun B hB => C.card_unitNeighbors_firstCircle_le_two B hB q hq1
    · intro x hx hxt
      refine ⟨C.unitNeighbors_secondSphere_finrank_le_two _
        (fun y hy => hS y (mem_near.mp hy).1) x hxt
        (fun _ hy => (mem_near.mp hy).2), ?_⟩
      intro z hz y hy
      obtain ⟨hy, hxy⟩ := mem_near.mp hy
      have hyc := (C.mem_firstCircle_or_mem_secondCircle_of_mem_spheres_of_dist_eq_one
        (hF x hx) (hS y hy) hxy).resolve_left hxt
      exact C.dist_eq_one_of_mem_firstSphere_mem_secondCircle (hF z hz) hyc
  · refine repair_side hn hdeg P (by decide : (1 : Fin 2) ≠ 0) q C.secondCircle h ?_ ?_ ?_
    · exact C.unitNeighbors_secondSphere_finrank_le_two _
        (fun x hx => hS x (mem_near.mp hx).1) q
        (fun he => hq0 (C.firstCircle_subset_firstSphere he))
        (fun _ hx => (mem_near.mp hx).2)
    · exact fun B hB => C.card_unitNeighbors_secondCircle_le_two B hB q hq0
    · intro x hx hxt
      refine ⟨C.unitNeighbors_firstSphere_finrank_le_two _
        (fun y hy => hF y (mem_near.mp hy).1) x hxt
        (fun _ hy => (mem_near.mp hy).2), ?_⟩
      intro z hz y hy
      obtain ⟨hy, hxy⟩ := mem_near.mp hy
      have hyc := (C.mem_firstCircle_or_mem_secondCircle_of_mem_spheres_of_dist_eq_one
        (hF y hy) (hS x hx) ((dist_comm y x).trans hxy)).resolve_right hxt
      exact (dist_comm z y).trans (C.dist_eq_one_of_mem_firstCircle_mem_secondSphere
        hyc (hS z hz))

end FiveCover

/-- The sharp five-dimensional upper bound under the stability and
minimum-degree hypotheses. -/
theorem five_cover {A : Finset (Point 5)} (hd : IsDiameterOne A) (hn : 100 ≤ A.card)
    (P : Stability.StablePartition (diameterGraph A) 2 (1 / 100))
    (hmin : ∀ v, (49 / 100 : ℝ) * A.card ≤ ((diameterGraph A).degree v : ℝ)) :
    diameterPairCount A ≤ turanNumber 2 A.card + A.card := by
  obtain ⟨C, hC⟩ := FiveCover.full_carrier hn P (FiveCover.highDegree_of_min hmin)
  exact C.weak_upper (by omega) hC (fun _ hx _ hy => hd.dist_le hx hy)

end Erdos223
