import PairValue1639

/-! The receiver is the actual torsion slice. Its two exponents and its size hold before any guest is chosen. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}
variable {C : Type u} [CommGroup C] {G H : Type u} [Group G] [Group H]
    {m n : ℕ}
variable {A : Type u} [AddCommGroup A] {I : Type u}
open scoped DirectSum
open PairingGroup
variable {t : A →+ A →+ Additive C} {T : Canvas κ B C}

abbrev Slice (t : A →+ A →+ Additive C) (h : ∀ x : A, m • x = 0) :=
  PairingGroup.torsionSlice (t := t) m h

variable {h : ∀ x : A, m • x = 0}

def sliceEq (D : EqValue B C) (t : A →+ A →+ Additive C) (h : ∀ x : A, m • x = 0) :=
  pullEq (pairValue D t) (Slice t h).subtype

theorem slice_size (hk : ℵ₀ ≤ κ) (hA : #A ≤ κ) (hC : #C ≤ κ) :
    #(Slice t h) ≤ κ := by
  let g : PairingGroup t ↪ (A × A) × Additive C :=
    ⟨fun x => ((x.left,x.right),x.center),by
      intro x y e
      have ha := Prod.mk.inj (Prod.mk.inj e).1
      exact extensionality ha.1 ha.2 (Prod.mk.inj e).2⟩
  apply (mk_subtype_le _).trans
  apply (mk_le_of_injective g.injective).trans
  simp only [mk_prod,lift_id]
  exact (mul_le_mul' ((mul_le_mul' hA hA).trans_eq (Cardinal.mul_eq_self hk))
    hC).trans_eq (Cardinal.mul_eq_self hk)

theorem form_kill (hn : ∀ x : A, n • x = 0) (x y : A) : n • t x y = 0 := by
  rw [← AddMonoidHom.nsmul_apply,← map_nsmul,hn,map_zero]
  rfl

theorem slice_bounds (hn : ∀ x : A, n • x = 0) (hc : n ∣ m.choose 2) :
    Bounds m n (Slice t h) := by
  constructor
  · intro x y z
    exact Subtype.ext (PairingGroup.classTwo x.val y.val z.val).eq
  · intro x
    apply Subtype.ext
    change x.val ^ m = (1 : PairingGroup t)
    have e : m • x.val.center = 0 := x.property
    exact extensionality ((pow_left _ _).trans (h _)) ((pow_right _ _).trans (h _))
      (by rw [pow_center,e,nsmul_zero_of_dvd (form_kill hn _ _) hc,zero_add];rfl)
  intro x y
  apply Subtype.ext
  change ⁅x.val,y.val⁆ ^ n = (1 : PairingGroup t)
  rw [commutator_coordinates]
  apply extensionality
  · rw [pow_left,smul_zero];rfl
  · rw [pow_right,smul_zero];rfl
  rw [pow_center,nsmul_sub,form_kill hn,form_kill hn,sub_zero,map_zero]
  simp only [smul_zero,zero_add]
  rfl

def into (T : Canvas κ B C) {K : Fiber κ B} {hg : ClassTwo K.Point}
    (U : Projection T K.congruence hg) (hb : Bounds m n K.Point)
    (t : A →+ A →+ Additive C) (h : ∀ x : A, m • x = 0) :
    Subgroup.center K.Point →* Slice t h :=
  ((axis t).comp U.J).codRestrict _ (by
    intro z
    have hz : z^m=1 := Subtype.ext (hb.powers z.val)
    change m • Additive.ofMul (U.J z) = 0
    rw [← ofMul_pow,← map_pow,hz,map_one,ofMul_one])

end IU1639.NamedGroup.Middle
