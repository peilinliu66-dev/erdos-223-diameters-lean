/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted definitions from
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/223.lean
The five definitions below use Point in place of Space. The proofs here
relate the two-element-subset formulation to the diameter graph.
-/

import ErdosProblems.Erdos223.Basic

namespace Erdos223

noncomputable def unitPairs {d : ℕ} (A : Finset (Point d)) : Finset (Finset (Point d)) := by
  classical
  exact (A.powersetCard 2).filter fun B => Metric.diam (B : Set (Point d)) = 1

noncomputable def pairCount {d : ℕ} (A : Finset (Point d)) : ℕ := (unitPairs A).card

def Configuration (d n : ℕ) (A : Finset (Point d)) : Prop :=
  A.card = n ∧ Metric.diam (A : Set (Point d)) = 1

def attainable (d n : ℕ) : Set ℕ :=
  {m | ∃ A : Finset (Point d), Configuration d n A ∧ pairCount A = m}

noncomputable def extremal (d n : ℕ) : ℕ := sSup (attainable d n)

open Finset
open scoped SimpleGraph

/-- Sending an edge to the set of its endpoints is a bijection even when
the ambient configuration has diameter different from one. -/
theorem pairCount_eq_diameterPairCount {d : ℕ} (A : Finset (Point d)) :
    pairCount A = diameterPairCount A := by
  classical
  unfold pairCount diameterPairCount
  symm
  refine card_bij (fun e _ => (e.map Subtype.val).toFinset) ?_ ?_ ?_
  · intro e
    refine Sym2.inductionOn e ?_
    intro x y h
    rw [SimpleGraph.mem_edgeFinset] at h
    have distxy : dist x.val y.val = 1 := h
    have hxy : x.val ≠ y.val := by
      intro e
      rw [e, dist_self] at distxy
      exact zero_ne_one distxy
    rw [Sym2.map_mk, Sym2.toFinset_mk_eq, unitPairs, mem_filter, mem_powersetCard]
    exact ⟨⟨insert_subset_iff.mpr ⟨x.property, singleton_subset_iff.mpr y.property⟩,
      card_eq_two.mpr ⟨x.val, y.val, hxy, rfl⟩⟩, by simpa [Metric.diam_pair] using distxy⟩
  · intro e _ e' _ he
    apply Sym2.map.injective (f := Subtype.val) Subtype.val_injective
    apply Sym2.ext
    intro x
    rw [← Sym2.mem_toFinset, he, Sym2.mem_toFinset]
  · intro B hB
    rw [unitPairs, mem_filter, mem_powersetCard] at hB
    obtain ⟨⟨hs, hc⟩, hdiam⟩ := hB
    obtain ⟨x, y, _, rfl⟩ := card_eq_two.mp hc
    obtain ⟨hx, hy⟩ := insert_subset_iff.mp hs
    let u : {a // a ∈ A} := ⟨x, hx⟩
    let v : {a // a ∈ A} := ⟨y, singleton_subset_iff.mp hy⟩
    refine ⟨s(u, v), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset]
      change dist x y = 1
      simpa [Metric.diam_pair] using hdiam
    · rw [Sym2.map_mk, Sym2.toFinset_mk_eq]

theorem attainable_eq_attainableCounts (d n : ℕ) :
    attainable d n = attainableCounts d n := by
  ext m
  simp only [attainable, attainableCounts, Set.mem_ofPred_eq, Configuration,
    IsDiameterOne, pairCount_eq_diameterPairCount, and_assoc]

theorem extremal_eq_f (d n : ℕ) : extremal d n = f d n := by
  rw [extremal, attainable_eq_attainableCounts, f]

theorem maximum_attained {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) :
    IsGreatest (attainable d n) (extremal d n) := by
  rw [extremal, attainable_eq_attainableCounts]
  have bound := attainableCounts_bddAbove d n
  exact ⟨Nat.sSup_mem (attainableCounts_nonempty d n hd hn) bound,
    fun _ h => le_csSup bound h⟩

end Erdos223
