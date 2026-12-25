import BTRowSheet
import BTPresentation
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Realize a guest and its quotient in one fixed vector space. The two
linear embeddings may be chosen independently. -/
namespace Blocks
universe u
open Cardinal IU.Root.Packing
variable {k : Type u} [Field k] {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}
    {G : Algebra k}

theorem sheet_of_equiv {Q B L D : Type u} [AddCommGroup Q] [Module k Q]
    [AddCommGroup D] [Module k D] {U : Submodule k D}
    (hG : Models lie T G.op) (q : Q →ₗ[k] Q →ₗ[k] Q) (π : G.V →ₗ[k] Q)
    (g : B × L → G.V) (onto : Function.Surjective π)
    (hom : ∀ x y, π (G.op x y) = q (π x) (π y)) (ann : Ann G.op (LinearMap.ker π))
    (nil : ∀ v, word q n v = 0) (gen : Width.AlgGenerates G.op g)
    (del : Width.BlockDeletes q (π ∘ g) Prod.fst) (f : G.V ≃ₗ[k] U)
    (z : Q →ₗ[k] D) (hz : Function.Injective z) :
    ∃ P : Sheet k D B L, P.Good lie T n ∧ Embeds G P.alg := by
  let m := (G.op.compl₁₂ f.symm.toLinearMap f.symm.toLinearMap).compr₂ f.toLinearMap
  let h := f.toLinearMap ∘ g
  let p := π.comp f.symm.toLinearMap
  have fm (x y : G.V) : f.toLinearMap (G.op x y) = m (f.toLinearMap x) (f.toLinearMap y) := by
    change f (G.op x y) = f (G.op (f.symm (f x)) (f.symm (f y)))
    rw [f.symm_apply_apply, f.symm_apply_apply]
  have pf (x : G.V) : p (f x) = π x := congrArg π (f.symm_apply_apply x)
  have pm (x y : U) : p (m x y) = q (p x) (p y) :=
    (pf (G.op (f.symm x) (f.symm y))).trans (hom _ _)
  have am : Ann m (LinearMap.ker p) := by
    intro x hx y
    obtain ⟨h₁,h₂⟩ := ann (f.symm x) hx (f.symm y)
    exact ⟨(congrArg f h₁).trans (map_zero f), (congrArg f h₂).trans (map_zero f)⟩
  have d : Width.BlockDeletes q (p ∘ h) Prod.fst := by
    rw [show p ∘ h = π ∘ g from funext fun j => pf (g j)]
    exact del
  have ker (x : U) : (z.comp p) x = 0 ↔ p x = 0 := by
    change z (p x) = 0 ↔ _
    rw [← map_zero z, hz.eq_iff]
  let P : Sheet k D B L := ⟨U,m,h,Set.univ,z.comp p⟩
  exact ⟨P, ⟨models_of_surjective hG f.toLinearMap fm f.surjective,
    generates_image gen f.toLinearMap fm f.surjective,
    fun j hj => (hj (Set.mem_univ _)).elim,
    ⟨Q,inferInstance,inferInstance,q⟩,p,onto.comp f.symm.surjective,pm,am,nil,d,ker⟩,
    f.toLinearMap,f.injective,fm⟩

theorem into_slots {A : Type u} [AddCommGroup A] [Module k A] {a : Cardinal.{u}}
    (hA : #A ≤ a) : ∃ f : A →ₗ[k] (Slot a →₀ k), Function.Injective f := by
  apply rank_le_iff_exists_linearMap.mp
  rw [rank_finsupp_self',mk_ord_toType]
  exact (rank_le_card k A).trans hA

theorem realize_sheet {μ a : Cardinal.{u}} (hm : Member lie T n μ G.op) (hg : #G.V ≤ a)
    (hμ : ℵ₀ ≤ μ) (hma : μ ≤ a) :
    ∃ P : Sheet k (Slot a →₀ k) (Slot a) (Slot μ), P.Good lie T n ∧ Embeds G P.alg := by
  obtain ⟨Q,aq,mq,q,π,g,onto,hom,ann,nil,gen,del⟩ := prepare_guest hm hg hμ hma
  obtain ⟨f,hf⟩ := into_slots (k := k) hg
  obtain ⟨z,hz⟩ := into_slots (k := k) ((mk_le_of_surjective onto).trans hg)
  exact sheet_of_equiv hm.1 q π g onto hom ann nil gen del (LinearEquiv.ofInjective f hf) z hz

end Blocks
