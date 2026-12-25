import BHPushModels

/-! Pushout on the entire base times the entire central donor. The mixed
product needs no globally measurable choice of representatives. -/
namespace Blocks
universe u
open Cardinal

variable {k A D B L : Type u} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup D] [Module k D] {m : A →ₗ[k] A →ₗ[k] A}
  {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ} {μ : Cardinal.{u}}

variable (K : Submodule k A) (ann : Ann m K) (Φ : A →ₗ[k] D)

noncomputable def lifted (ann : Ann m K) : (A ⧸ K) →ₗ[k] (A ⧸ K) →ₗ[k] A := by
  have left : K ≤ LinearMap.ker m := fun x hx =>
    LinearMap.mem_ker.mpr (LinearMap.ext fun y => (ann _ hx y).1)
  let l := K.liftQ m left
  have right : K ≤ LinearMap.ker l.flip := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro t
    obtain ⟨y,rfl⟩ := K.mkQ_surjective t
    exact (ann _ hx y).2
  exact (K.liftQ l.flip right).flip

theorem lifted_mk (x y : A) :
    lifted K ann (K.mkQ x) (K.mkQ y) = m x y := rfl

def pushMap : A →ₗ[k] ((A ⧸ K) × D) := K.mkQ.prod Φ

noncomputable def pushOp :
    ((A ⧸ K) × D) →ₗ[k] ((A ⧸ K) × D) →ₗ[k] ((A ⧸ K) × D) :=
  let p := LinearMap.fst k (A ⧸ K) D
  ((lifted K ann).compl₁₂ p p).compr₂ (pushMap K Φ)

noncomputable def pushout : Algebra k :=
  ⟨(A ⧸ K) × D,inferInstance,inferInstance,pushOp K ann Φ⟩

theorem pushOp_mk (x y : A) (d e : D) :
    pushOp K ann Φ (K.mkQ x,d) (K.mkQ y,e) = (K.mkQ (m x y), Φ (m x y)) := rfl

theorem pushMap_hom (x y : A) :
    pushMap K Φ (m x y) = pushOp K ann Φ (pushMap K Φ x) (pushMap K Φ y) := rfl

theorem pushMap_zero (x : A) :
    pushMap K Φ x = 0 ↔ x ∈ K ∧ Φ x = 0 := by
  change (K.mkQ x,Φ x) = (0,0) ↔ _
  rw [Prod.mk.injEq,mkQ_zero]

theorem pushMap_ker : LinearMap.ker (pushMap K Φ) = K ⊓ LinearMap.ker Φ := by
  exact Submodule.ext (fun x => pushMap_zero K Φ x)

theorem push_models (he : Exact lie T n) (hm : Models lie T m) :
    Models lie T (pushOp K ann Φ) := by
  let p := (pushMap K Φ).coprod (LinearMap.inr k (A ⧸ K) D)
  have ep (x : A) (d : D) : p (x,d) = (K.mkQ x, Φ x + d) := by
    change (K.mkQ x + 0,Φ x + d) = _
    rw [add_zero]
  refine models_of_surjective (centralSum_models (D := D) he hm) p ?_ ?_
  · rintro ⟨x,d⟩ ⟨y,e⟩
    change p (m x y,0) = _
    rw [ep,ep,ep,pushOp_mk,add_zero]
  · rintro ⟨q,d⟩
    obtain ⟨x,rfl⟩ := K.mkQ_surjective q
    exact ⟨(x,d - Φ x), by rw [ep,add_sub_cancel]⟩

theorem push_member (he : Exact lie T n) (hm : Models lie T m) (g : B × L → A)
    (gen : Width.AlgGenerates m g) (del : Width.BlockDeletes m g Prod.fst)
    (hL : #L ≤ μ) (top : ∀ v, word m n v ∈ K)
    (inv : ∀ s : Set B, ∀ x ∈ K, retain gen del s x ∈ K) :
    Member lie T n μ (pushOp K ann Φ) := by
  let q := quotMul m K ann
  let π := LinearMap.fst k (A ⧸ K) D
  have proj := quotMul_mk K ann
  refine ⟨push_models K ann Φ he hm,
    A ⧸ K,inferInstance,inferInstance,q,π,fun x => ⟨(x,0),rfl⟩,?_,?_,?_,
    B × L,B,K.mkQ ∘ g,Prod.fst,generates_image gen K.mkQ proj K.mkQ_surjective,?_,?_⟩
  · intro x y
    rfl
  · intro x hx y
    have hx' : x.1 = 0 := hx
    change pushMap K Φ (lifted K ann x.1 y.1) = 0 ∧
      pushMap K Φ (lifted K ann y.1 x.1) = 0
    simp [hx']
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
