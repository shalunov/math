import IU1077FillingSequence
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Development Function Subgroup Set

variable (ns : ¬ Stops) (e : ℕ → Seed) (l : ℕ → List Seed)
variable (he : Surjective e) (hl : Surjective l)

include he hl in
theorem limit_periodic (x : (series ns e l).Limit) : IsOfFinOrder x := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (series ns e l).total x
  obtain ⟨i,hi⟩ := run_tasks he hl (.inl g)
  have a := (advance ns e l i).2.2.1
  rw [hi,answered] at a
  exact ((series ns e l).finish (i+1)).isOfFinOrder a

include he hl in
theorem limit_small (K : Subgroup (series ns e l).Limit) (hk : K.FG) (hp : K ≠ ⊤) :
    Finite K := by
  let B := series ns e l
  obtain ⟨S,hS,hs⟩ := (Subgroup.fg_iff K).mp hk
  have onto : Surjective B.toLimit := QuotientGroup.mk'_surjective _
  let T := surjInv onto '' S
  have ht : T.Finite := hs.image _
  let w := ht.toFinset.toList
  have eq : K = (genList w).map B.toLimit := by
    have hw : {g | g ∈ w} = T := by
      ext g; simp [w,ht.mem_toFinset]
    have him : B.toLimit '' T = S := by
      unfold T
      rw [image_image]
      simp only [surjInv_eq,image_id']
    rw [genList,hw,MonoidHom.map_closure,him,hS]
  obtain ⟨i,hi⟩ := run_tasks he hl (.inr w)
  have a := (advance ns e l i).2.2.1
  rw [hi,answered] at a
  have wmap : ((genList w).map (B.atStage (i+1))).map (B.finish (i+1)) = K := by
    rw [map_map,eq]
    rfl
  rcases a with a|a
  · rw [← wmap]
    exact finite_elementary_image _ _ a (limit_periodic ns e l he hl)
  change (genList w).map (B.atStage (i+1)) = ⊤ at a
  rw [a,Subgroup.map_top,MonoidHom.range_eq_top.mpr (B.finish_onto _)] at wmap
  exact (hp wmap.symm).elim

theorem limit_prime (K : Subgroup (series ns e l).Limit) (hf : Finite K) :
    Nat.card K = 1 ∨ Nat.Prime (Nat.card K) := by
  obtain ⟨n,h⟩ := (series ns e l).lift_size K 1 (by rw [map_one]; exact K.one_mem)
  obtain ⟨T,ht,_,heq⟩ := h n le_rfl
  rw [heq]
  exact (stage_ok ns e l n).finite_control T ht

include he hl in
theorem limit_quasi : QuasiFinite (series ns e l).Limit := by
  let B := series ns e l
  have fg := limit_small ns e l he hl
  by_contra bad
  obtain ⟨d,_,run⟩ := B.large_births fg bad
  obtain ⟨δ,hδ⟩ := (stage_ok ns e l 0).hyperbolic
  obtain ⟨n,_,K,hK,hk,_⟩ := run seedWords 0 δ 1 hδ
  rcases (stage_ok ns e l (n+1)).finite_control K hK.1 with t|t
  · exact hk.ne t.symm
  exact hK.2.1 t

/-- This specific alternating strategy either encounters a finite
power/forcing obstruction or produces the asserted genuine quotient.
The obstruction has not been excluded. -/
theorem filling_alternative :
    Stops ∨ ∃ N : Subgroup Seed, ∃ _hn : N.Normal,
      Infinite (Seed ⧸ N) ∧ IsSimpleGroup (Seed ⧸ N) ∧ QuasiFinite (Seed ⧸ N) ∧
      Kazhdan (Seed ⧸ N) ∧ icc (Seed ⧸ N) ∧
      (∀ K : Subgroup (Seed ⧸ N), Finite K → Nat.card K = 1 ∨ Nat.Prime (Nat.card K)) := by
  by_cases stop : Stops
  · exact Or.inl stop
  obtain ⟨u,_,v,hu,_,hv⟩ := seedWords.enumerate
  let A := series stop u v
  have ht := protected_tests stop u v
  have hi : Infinite A.Limit := A.limit_infinite u ht (fun i => (stage_ok stop u v i).infinite)
  have hc := A.limit_icc u ht (fun i => (stage_ok stop u v i).conjugates) hu
  have hq := limit_quasi stop u v hu hv
  exact Or.inr ⟨A.total,A.totalNormal,hi,icc_simple hc hq,hq,A.transport kernel_property,
    hc,limit_prime stop u v⟩

end
end IU1077.Cap.Filling
