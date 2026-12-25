import BHost
import BHQuotient
import BHRetain
import Mathlib.LinearAlgebra.Isomorphisms

/-! Quotient construction of a host and the descent of an embedding.
The two quotient kernels are kept separate. -/
namespace Blocks
open Cardinal
universe u

variable {k B L : Type u} [Field k] {E G H : Algebra k}
    {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ} {μ : Cardinal.{u}}

theorem embeds_through (f : E.V →ₗ[k] G.V) (h : E.V →ₗ[k] H.V)
    (onto : Function.Surjective f) (mf : ∀ x y, f (E.op x y) = G.op (f x) (f y))
    (mh : ∀ x y, h (E.op x y) = H.op (h x) (h y))
    (ker : ∀ x, f x = 0 ↔ h x = 0) : Embeds G H := by
  have le : LinearMap.ker f ≤ LinearMap.ker h := fun x hx => (ker x).mp hx
  let p : G.V →ₗ[k] H.V := (LinearMap.liftOfSurjective onto) ⟨h,le⟩
  have eq (x : E.V) : p (f x) = h x := LinearMap.equivOfSurjective_apply onto le
  refine ⟨p,?_,?_⟩
  · intro x y he
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    rw [eq,eq] at he
    rw [← sub_eq_zero,← map_sub,ker,map_sub,he,sub_self]
  · intro x y
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    rw [← mf,eq,mh,eq,eq]

theorem mkQ_zero {A : Type u} [AddCommGroup A] [Module k A] (U : Submodule k A) (x : A) :
    U.mkQ x = 0 ↔ x ∈ U := by
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]

theorem double_quotient (he : Models lie T E.op) (g : B × L → E.V)
    (gen : Width.AlgGenerates E.op g) (del : Width.BlockDeletes E.op g Prod.fst)
    (hL : #L ≤ μ) (K U : Submodule k E.V) (sub : U ≤ K) (ann : Ann E.op K)
    (top : ∀ v, word E.op n v ∈ K)
    (inv : ∀ s : Set B, ∀ x ∈ K, retain gen del s x ∈ K) :
    ∃ (H : Algebra k) (p : E.V →ₗ[k] H.V), Member lie T n μ H.op ∧
      Function.Surjective p ∧ (∀ x y, p (E.op x y) = H.op (p x) (p y)) ∧
      (∀ x, p x = 0 ↔ x ∈ U) := by
  have hu : Ann E.op U := fun x hx => ann x (sub hx)
  let h := quotMul E.op U hu
  let q := quotMul E.op K ann
  let π := U.liftQ K.mkQ (by rw [Submodule.ker_mkQ]; exact sub)
  have hπ (x : E.V) : π (U.mkQ x) = K.mkQ x := rfl
  have hom := quotMul_mk U hu
  have proj := quotMul_mk K ann
  refine ⟨⟨E.V ⧸ U,inferInstance,inferInstance,h⟩, U.mkQ, ?_,
    U.mkQ_surjective,hom,mkQ_zero U⟩
  refine ⟨models_of_surjective he U.mkQ hom U.mkQ_surjective,
    E.V ⧸ K,inferInstance,inferInstance,q,π,?_,?_,?_,?_,
    B × L,B,K.mkQ ∘ g,Prod.fst,generates_image gen K.mkQ proj K.mkQ_surjective,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := K.mkQ_surjective x
    exact ⟨U.mkQ x,hπ x⟩
  · intro x y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective x
    obtain ⟨y,rfl⟩ := U.mkQ_surjective y
    rfl
  · intro x hx y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective x
    obtain ⟨y,rfl⟩ := U.mkQ_surjective y
    rw [LinearMap.mem_ker,hπ,mkQ_zero] at hx
    change U.mkQ (E.op x y) = 0 ∧ U.mkQ (E.op y x) = 0
    rw [(ann x hx y).1,(ann x hx y).2,map_zero]
    exact ⟨rfl,rfl⟩
  · intro v
    choose w hw using fun i => K.mkQ_surjective (v i)
    have hv : K.mkQ ∘ w = v := funext hw
    rw [← hv, ← map_word K.mkQ proj,mkQ_zero]
    exact top w
  · intro i
    let d := retain gen del ({i}ᶜ : Set B)
    let d' := K.mapQ K d (fun x hx => inv _ x hx)
    refine ⟨d',?_,?_,?_⟩
    · intro x y
      obtain ⟨x,rfl⟩ := K.mkQ_surjective x
      obtain ⟨y,rfl⟩ := K.mkQ_surjective y
      exact congrArg K.mkQ (retain_mul gen del _ x y)
    · intro j hj
      change K.mkQ (d (g j)) = 0
      rw [show d (g j) = 0 from retain_kill gen del _ j (fun h => h hj),map_zero]
    · intro j hj
      exact congrArg K.mkQ (retain_keep gen del _ j hj)
  · intro i
    let t : {j : B × L | j.1 = i} → L := fun j => j.val.2
    have ht : Function.Injective t := by
      intro a b h
      exact Subtype.ext (Prod.ext (a.property.trans b.property.symm) h)
    exact (mk_le_of_injective ht).trans hL

end Blocks
