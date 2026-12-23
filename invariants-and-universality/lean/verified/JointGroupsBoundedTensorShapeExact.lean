module
public import JointGroupsBoundedLawExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure AbBoundedCode (b : Cardinal.{u}) (n : ℕ) where
  verts : Set b.ord.ToType
  agroup : AddCommGroup verts
  killed : letI := agroup; ∀ x : verts, n • x = 0

structure BoundedTensorCode (b : Cardinal.{u}) (n : ℕ) where
  left : AbBoundedCode b n
  right : AbBoundedCode b n
  color : AbBoundedCode b n
  form :
    letI := left.agroup
    letI := right.agroup
    letI := color.agroup
    left.verts →+ right.verts →+ color.verts

def BoundedTensorReceives {a b : Cardinal.{u}} {n : ℕ}
    (A : BoundedTensorCode a n) (H : BoundedTensorCode b n) : Prop :=
  letI := A.left.agroup
  letI := A.right.agroup
  letI := A.color.agroup
  letI := H.left.agroup
  letI := H.right.agroup
  letI := H.color.agroup
  ∃ (l : A.left.verts →+ H.left.verts) (r : A.right.verts →+ H.right.verts)
    (c : A.color.verts →+ H.color.verts), Function.Injective l ∧ Function.Injective r ∧
      Function.Injective c ∧ ∀ x y, H.form (l x) (r y) = c (A.form x y)

def BoundedTensorCover (n : ℕ) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (BoundedTensorReceives (a:=a) (b:=b) (n:=n)) q

def BoundedDerivedCover (n : ℕ) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (A : DerivedBoundedCode a n) (H : DerivedBoundedCode b n) => A.val.receives H.val) q

def BoundedExponentCover (e : ℕ) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (A : ExponentBoundedCode a e) (H : ExponentBoundedCode b e) => A.val.receives H.val) q

theorem abBounded_size {b : Cardinal.{u}} {n : ℕ} (V : AbBoundedCode b n) :
    Cardinal.mk V.verts ≤ b :=
  (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b)

section AbNormalization
variable {A : Type u} [AddCommGroup A] {b : Cardinal.{u}} {n : ℕ}
variable (hn : ∀ x : A, n • x = 0) (hA : Cardinal.mk A ≤ b)

include hn in
def normalAb : AbBoundedCode b n :=
  let f := toOrdinalSlots hA
  let E := Equiv.ofInjective f f.injective
  letI := E.symm.addCommGroup
  ⟨Set.range f,inferInstance,fun x => by
    let e := E.symm.addEquiv
    apply e.injective
    rw [map_nsmul,map_zero]
    exact hn _⟩

def normalAbIso : letI := (normalAb hn hA).agroup; A ≃+ (normalAb hn hA).verts :=
  let f := toOrdinalSlots hA
  let E := Equiv.ofInjective f f.injective
  letI := E.symm.addCommGroup
  E.symm.addEquiv.symm

end AbNormalization

def rectPostcomp {L R D E : Type u} [AddCommGroup L] [AddCommGroup R] [AddCommGroup D]
    [AddCommGroup E] (f : D →+ E) (t : L →+ R →+ D) : L →+ R →+ E where
  toFun x := f.comp (t x)
  map_zero' := by ext y; simp
  map_add' := by intro x y; ext z; simp

section TensorNormalization
variable {L R D : Type u} [AddCommGroup L] [AddCommGroup R] [AddCommGroup D]
variable {b : Cardinal.{u}} {n : ℕ}
variable (hL : ∀ x : L, n • x = 0) (hR : ∀ x : R, n • x = 0) (hD : ∀ x : D, n • x = 0)
variable (cL : Cardinal.mk L ≤ b) (cR : Cardinal.mk R ≤ b) (cD : Cardinal.mk D ≤ b)

abbrev normalL := normalAb hL cL
abbrev normalR := normalAb hR cR
abbrev normalC := normalAb hD cD

def normalTensor (t : L →+ R →+ D) : BoundedTensorCode b n :=
  letI := (normalL hL cL).agroup
  letI := (normalR hR cR).agroup
  letI := (normalC hD cD).agroup
  ⟨normalL hL cL,normalR hR cR,normalC hD cD,
    rectPostcomp (normalAbIso hD cD).toAddMonoidHom
      (formPullback (normalAbIso hL cL).symm.toAddMonoidHom (normalAbIso hR cR).symm.toAddMonoidHom t)⟩

theorem boundedTensor_readNormalized (t : L →+ R →+ D) {c : Cardinal.{u}}
    (H : BoundedTensorCode c n) (h : BoundedTensorReceives (normalTensor hL hR hD cL cR cD t) H) :
    letI := H.left.agroup
    letI := H.right.agroup
    letI := H.color.agroup
    ∃ (l : L →+ H.left.verts) (r : R →+ H.right.verts) (z : D →+ H.color.verts),
      Function.Injective l ∧ Function.Injective r ∧ Function.Injective z ∧
      ∀ x y, H.form (l x) (r y) = z (t x y) := by
  let : AddCommGroup H.left.verts := H.left.agroup
  let : AddCommGroup H.right.verts := H.right.agroup
  let : AddCommGroup H.color.verts := H.color.agroup
  let : AddCommGroup (normalL hL cL).verts := (normalL hL cL).agroup
  let : AddCommGroup (normalR hR cR).verts := (normalR hR cR).agroup
  let : AddCommGroup (normalC hD cD).verts := (normalC hD cD).agroup
  let : AddCommGroup (normalTensor hL hR hD cL cR cD t).left.verts :=
    (normalTensor hL hR hD cL cR cD t).left.agroup
  let : AddCommGroup (normalTensor hL hR hD cL cR cD t).right.verts :=
    (normalTensor hL hR hD cL cR cD t).right.agroup
  let : AddCommGroup (normalTensor hL hR hD cL cR cD t).color.verts :=
    (normalTensor hL hR hD cL cR cD t).color.agroup
  obtain ⟨l,r,z,hl,hr,hz,hf⟩ := h
  let L' := normalAbIso hL cL
  let R' := normalAbIso hR cR
  let D' := normalAbIso hD cD
  refine ⟨l.comp L'.toAddMonoidHom,r.comp R'.toAddMonoidHom,z.comp D'.toAddMonoidHom,
    hl.comp L'.injective,hr.comp R'.injective,hz.comp D'.injective,fun x y => ?_⟩
  have hh := hf (L' x) (R' y)
  change H.form (l (L' x)) (r (R' y)) = z (D' (t (L'.symm (L' x)) (R'.symm (R' y)))) at hh
  change H.form (l (L' x)) (r (R' y)) = z (D' (t x y))
  simpa only [L'.symm_apply_apply,R'.symm_apply_apply] using hh

end TensorNormalization

#print axioms boundedTensor_readNormalized
end
end IU.Root.Ch17.JointGroups
