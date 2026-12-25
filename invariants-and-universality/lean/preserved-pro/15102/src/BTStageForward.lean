import BTStage
import BTPower

namespace Blocks.Stage
open Cardinal
variable {k D : Type} [Field k] [AddCommGroup D] [Module k D]
    {lie : Bool} {T : Set (Term k × Term k)} {m n : ℕ}
    {H : (Fin (n+1) → ℝ) → Sheet.Values n ℕ D}

theorem local_stage [Countable k] (lie : Bool) (T : Set (Term k × Term k))
    (m n : ℕ) (H : (Fin (n+1) → ℝ) → Sheet.Values n ℕ D) :
    ∃ F : Stage k m, Models lie T F.E.op ∧ Countable F.E.V ∧
      ∀ (v : Fin m → ℝ) (i : Sheet.readers lie T n H),
        ∃ p : F.E.V →ₗ[k] i.val.U,
          (∀ x y, p (F.E.op x y) = i.val.op (p x) (p y)) ∧
          ∀ j, p (F.g j) = i.val.g (v j.1,j.2) := by
  let I := (Fin m → ℝ) × ↥(Sheet.readers lie T n H)
  let P : I → Algebra k := fun i => i.2.val.alg
  let a : ∀ i, Fin m × ℕ → (P i).V := fun i j => i.2.val.g (i.1 j.1,j.2)
  have hP (i : I) : Models lie T (P i).op := i.2.property.1.1
  obtain ⟨E,g,modl,gen,del,p,hom,seed,_⟩ := product_generated P hP a Prod.fst
  have count : Countable E.V := mk_le_aleph0_iff.mp
    (gen_card gen le_rfl (mk_le_aleph0_iff.mpr inferInstance) (mk_le_aleph0_iff.mpr inferInstance))
  refine ⟨⟨E,g,gen,del⟩,modl,count,fun v i => ?_⟩
  exact ⟨p (v,i) Set.univ,hom _ _,fun j => (seed _ _ j).trans (ite_eq_left (Set.mem_univ _))⟩

variable (F : Stage k m)

theorem fits_of_map (P : Sheet k D ℝ ℕ) (hp : P.Good lie T n)
    (v : Fin m → ℝ) (u : F.E.V →ₗ[k] P.U)
    (hom : ∀ x y, u (F.E.op x y) = P.op (u x) (u y))
    (seed : ∀ j, u (F.g j) = P.g (v j.1,j.2)) :
    F.Fits n v (P.U.subtype.comp u) (P.base.comp u) := by
  obtain ⟨_,gen,_,Q,π,onto,mul,ann,nil,del,ker⟩ := hp
  have gq := generates_image gen π mul onto
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    have eq : u x = 0 := Subtype.ext hx
    rw [LinearMap.comp_apply,eq,map_zero]
  · intro x hx y
    have hz := (ker _).mp hx
    have h := ann _ hz (u y)
    simp only [LinearMap.comp_apply,hom,h.1,h.2,map_zero,and_self]
  · intro w
    rw [LinearMap.comp_apply,ker,map_word u hom,map_word π mul,nil]
  · intro s hs x hx
    let t := v '' s
    have cut (z : F.E.V) :
        π (u (retain F.gen F.del s z)) = retain gq del t (π (u z)) := by
      refine F.gen (fun y => π (u (retain F.gen F.del s y)) = retain gq del t (π (u y)))
        (by simp) ?_ ?_ ?_ ?_ z
      · intro j
        by_cases hj : j.1 ∈ s
        · rw [retain_keep F.gen F.del s j hj,seed]
          exact (retain_keep gq del t (v j.1,j.2) ⟨j.1,hj,rfl⟩).symm
        · have hout : v j.1 ∉ t := by
            rintro ⟨i,hi,eq⟩
            exact hj (hs i _ eq hi)
          rw [retain_kill F.gen F.del s j hj,map_zero,map_zero,seed]
          exact (retain_kill gq del t (v j.1,j.2) hout).symm
      · intro a b ha hb
        simp only [map_add,ha,hb]
      · intro a b hb
        simp only [map_smul,hb]
      · intro a b ha hb
        simp only [retain_mul,hom,mul,ha,hb]
    rw [LinearMap.comp_apply,ker,cut,(ker _).mp hx,map_zero]
  · intro i j l h
    simp only [LinearMap.comp_apply,seed,h]

end Blocks.Stage
