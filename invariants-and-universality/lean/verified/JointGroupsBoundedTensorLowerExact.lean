module
public import JointGroupsBoundedTensorReadExact
public import JointGroupsBoundedTensorUpperExact

@[expose] public section
open scoped Cardinal commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

section Lower
variable {a : Cardinal.{u}} {n : ℕ} (A : BoundedTensorCode a n)
local instance boundedLowerInputLeftAddGroup : AddCommGroup A.left.verts := A.left.agroup
local instance boundedLowerInputRightAddGroup : AddCommGroup A.right.verts := A.right.agroup
local instance boundedLowerInputColorAddGroup : AddCommGroup A.color.verts := A.color.agroup

abbrev TensorGuest := PaddedGroup A.color.killed A.form

theorem tensorGuest_size (ha : ℵ₀ ≤ a) : Cardinal.mk (TensorGuest A) ≤ a :=
  paddedGroup_size A.color.killed A.form ha (abBounded_size A.left) (abBounded_size A.right)
    (abBounded_size A.color)

def tensorGuestDerived (ha : ℵ₀ ≤ a) : DerivedBoundedCode a n :=
  ⟨normalGroup (TensorGuest A) (tensorGuest_size A ha),normalGroup_derivedBounded
    (tensorGuest_size A ha) PairingGroup.classTwo (paddedGroup_derived_killed A.color.killed A.form)⟩

def tensorGuestExponent (ha : ℵ₀ ≤ a) {e : ℕ} (h₁ : n ∣ e) (h₂ : n ∣ e.choose 2) :
    ExponentBoundedCode a e :=
  ⟨normalGroup (TensorGuest A) (tensorGuest_size A ha),normalGroup_exponentBounded
    (tensorGuest_size A ha) PairingGroup.classTwo
    (paddedGroup_exponent A.color.killed A.form A.left.killed A.right.killed h₁ h₂)⟩

variable {b : Cardinal.{u}} (H : BoundedGroup b)
local instance boundedLowerOriginalGroup : Group H.verts := H.group
variable (hc : ClassTwo H.verts) (hd : ExponentDivides n (commutator H.verts))

abbrev GuestPaddedForm := paddedForm A.color.killed A.form

def paddedGuestRow :
    Multiplicative A.left.verts →* TensorGuest A :=
  (PairingGroup.row (GuestPaddedForm A)).comp
    (AddMonoidHom.inl A.left.verts A.color.verts).toMultiplicative

def paddedGuestCol :
    Multiplicative A.right.verts →* TensorGuest A :=
  (PairingGroup.col (GuestPaddedForm A)).comp
    (AddMonoidHom.inl A.right.verts (PadCyclic.{u} n)).toMultiplicative

def paddedGuestCenter (f : TensorGuest A →* H.verts) :
    Multiplicative A.color.verts →* commutator H.verts :=
  (f.comp (PairingGroup.centerEmbedding (GuestPaddedForm A))).codRestrict (commutator H.verts)
    (fun z => commutator_map_mem f ⟨_,paddedCenter_derived A.color.killed A.form z⟩)

theorem paddedGuestCenter_injective (f : TensorGuest A →* H.verts) (hf : Function.Injective f) :
    Function.Injective (paddedGuestCenter A H f) := by
  intro x y h
  apply PairingGroup.centerEmbedding_injective (t:=GuestPaddedForm A)
  apply hf
  exact congrArg (fun k : commutator H.verts => k.val) h

theorem adjacentPadded_commutator (f : TensorGuest A →* H.verts) (x : A.left.verts) (y : A.right.verts) :
    ⁅f (paddedGuestRow A (Multiplicative.ofAdd x)),f (paddedGuestCol A (Multiplicative.ofAdd y))⁆ =
      (paddedGuestCenter A H f (Multiplicative.ofAdd (A.form x y))).val := by
  rw [← map_commutatorElement]
  change f (⁅PairingGroup.row (GuestPaddedForm A) (Multiplicative.ofAdd (x,0)),
    PairingGroup.col (GuestPaddedForm A) (Multiplicative.ofAdd (y,0))⁆) =
      f (PairingGroup.centerEmbedding (GuestPaddedForm A) (Multiplicative.ofAdd (A.form x y)))
  rw [PairingGroup.row_col_commutator,paddedForm_plain]

theorem derivedReadForm_apply_on_axes (x y : ReadAxis (n:=n) H) :
    letI := centerQuotientCommGroup hc
    letI := derivedCommGroup hc
    derivedReadForm (n:=n) H hc x y = commutatorForm hc (MonoidHom.id _) x.1 y.1 := rfl

theorem paddedGuest_reads_tensor (hab : a ≤ b) (hb : ℵ₀ ≤ b)
    (f : TensorGuest A →* H.verts) (hf : Function.Injective f) :
    BoundedTensorReceives A (boundedTensorRead H hc hd hb) := by
  let : CommGroup (CenterQuotient H.verts) := centerQuotientCommGroup hc
  let : CommGroup (commutator H.verts) := derivedCommGroup hc
  let q := QuotientGroup.mk' (Subgroup.center H.verts)
  let l : A.left.verts →+ Visible H := (q.comp (f.comp (paddedGuestRow A))).toAdditive
  let r : A.right.verts →+ Visible H := (q.comp (f.comp (paddedGuestCol A))).toAdditive
  let d : A.color.verts →+ Deriv H := (paddedGuestCenter A H f).toAdditive
  have hdi : Function.Injective d := paddedGuestCenter_injective A H f hf
  obtain ⟨l',hli⟩ := embed_passiveSlots (b:=b) (n:=n) A.left.killed ((abBounded_size A.left).trans hab)
  obtain ⟨r',hri⟩ := embed_passiveSlots (b:=b) (n:=n) A.right.killed ((abBounded_size A.right).trans hab)
  let l₁ : A.left.verts →+ ReadAxis (n:=n) H := l.prod l'
  let r₁ : A.right.verts →+ ReadAxis (n:=n) H := r.prod r'
  have hl₁ : Function.Injective l₁ := fun _ _ h => hli (congrArg Prod.snd h)
  have hr₁ : Function.Injective r₁ := fun _ _ h => hri (congrArg Prod.snd h)
  have hh (x : A.left.verts) (y : A.right.verts) :
      derivedReadForm (n:=n) H hc (l₁ x) (r₁ y) = d (A.form x y) := by
    let g := f (paddedGuestRow A (Multiplicative.ofAdd x))
    let k := f (paddedGuestCol A (Multiplicative.ofAdd y))
    have hg : (l₁ x).1 = Additive.ofMul (q g) := rfl
    have hk : (r₁ y).1 = Additive.ofMul (q k) := rfl
    rw [derivedReadForm_apply_on_axes H hc,hg,hk]
    have hp : Additive.ofMul (q g) = Additive.ofMul (g : CenterQuotient H.verts) := rfl
    have hq : Additive.ofMul (q k) = Additive.ofMul (k : CenterQuotient H.verts) := rfl
    rw [hp,hq]
    exact (commutatorForm_on (D:=Deriv H) hc (MonoidHom.id (commutator H.verts)) g k).trans
      (Subtype.ext (adjacentPadded_commutator A H f x y))
  exact boundedTensor_into_normalized A
    (readAxis_killed H hc hd) (readAxis_killed H hc hd) (deriv_killed H hd)
    (readAxis_size H hb) (readAxis_size H hb) (deriv_size H) (derivedReadForm H hc)
    l₁ r₁ d hl₁ hr₁ hdi hh

theorem normalPaddedGuest_reads_tensor (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (h : (normalGroup (TensorGuest A) (tensorGuest_size A ha)).receives H) :
    BoundedTensorReceives A (boundedTensorRead H hc hd (ha.trans hab)) := by
  let size := tensorGuest_size A ha
  let : Group (normalGroup (TensorGuest A) size).verts := (normalGroup _ size).group
  let e := normalGroupIso size
  exact paddedGuest_reads_tensor A H hc hd hab (ha.trans hab)
    (h.choose.comp e.toMonoidHom) (h.choose_spec.comp e.injective)
end Lower

#print axioms normalPaddedGuest_reads_tensor
end
end IU.Root.Ch17.JointGroups
