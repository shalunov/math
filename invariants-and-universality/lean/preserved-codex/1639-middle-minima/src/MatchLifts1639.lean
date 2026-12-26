import Colors1639
import Receiver1639
import LimitMap1639
import TailBounds1639

/-! Correcting the central component of every chosen lift. The resulting element lies in the fixed m-torsion slice, even when d is zero. -/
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
variable {T : Canvas κ B C} {K : Fiber κ B} {hg : ClassTwo K.Point}
  {U : Projection T K.congruence hg} {a : SmallDivisible κ} {x y : K.Point}
variable {l : ℕ} {A : Type u} [AddCommGroup A] {t : A →+ A →+ Additive C}
  {h : ∀ x : A, m • x = 0}
open PairingGroup

variable (W : U.Basis n l) (hb : Bounds m n K.Point)

def topPower (i : W.S) : Subgroup.center K.Point :=
  ⟨W.g i ^ W.deg i,W.central i⟩

include hb in
theorem choose_root (hd : n ∣ m) (i : W.S) :
    ∃ c : C, c ^ m = 1 ∧ c ^ W.deg i = U.J (topPower W i) := by
  by_cases hv : W.deg i = 0
  · have he : topPower W i = 1 := Subtype.ext (by
      change W.g i ^ W.deg i = 1
      rw [hv,pow_zero])
    exact ⟨1,one_pow _,by rw [he,map_one,one_pow]⟩
  obtain ⟨c,hc⟩ := T.root (U.J (topPower W i)) _ hv
  obtain ⟨d,he⟩ := (W.divides i).trans hd
  have hpow : topPower W i ^ d = 1 := by
    apply Subtype.ext
    change (W.g i ^ W.deg i) ^ d = 1
    rw [← pow_mul,← he]
    exact hb.powers _
  exact ⟨c,by rw [he,pow_mul,hc,← map_pow,hpow,map_one],hc⟩

theorem agree_into : Agrees (sliceEq T.D t h) (into T U hb t h) := by
  intro a b
  change (pairValue T.D t).eq (axis t (U.J a)) (axis t (U.J b)) = _
  rw [axis_eq,U.faithful]

theorem central_into (z : Subgroup.center K.Point) :
    into T U hb t h z ∈ Subgroup.center (Slice t h) :=
  Subgroup.mem_center_iff.mpr fun x =>
    Subtype.ext (Subgroup.mem_center_iff.mp (axis_comm (t := t) (U.J z)) x.val)

theorem match_lifts (hs : #W.S ≤ κ) (hd : n ∣ m) (ht : Handles κ n t) :
    ∃ f, Matches W (into T U hb t h) f := by
  obtain ⟨r,c,hkill,hzero,hvalue⟩ := W.realize ht hs
  choose b ho hr using choose_root W hb hd
  let a (i : W.S) : PairingGroup t := ⟨r i,c i,Additive.ofMul (b i)⟩
  have ha (i : W.S) : a i ∈ Slice t h := by
    change m • Additive.ofMul (b i) = 0
    rw [← ofMul_pow,ho,ofMul_one]
  let f (i) : Slice t h := ⟨a i,ha i⟩
  refine ⟨f,fun x y z => Subtype.ext (PairingGroup.classTwo x.val y.val z.val).eq,
    central_into hb,fun i j => ⟨W.mark i j,Prod.ext rfl (Subtype.ext ?_)⟩,
    fun i => ⟨topPower W i,Prod.ext rfl (Subtype.ext ?_)⟩⟩
  · change axis t (U.J (W.mark i j)) = ⁅a i,a j⁆
    rw [commutator_coordinates]
    exact extensionality rfl rfl (hvalue i j).symm
  change axis t (U.J (topPower W i)) = (a i) ^ W.deg i
  have hdiag : t (a i).left (a i).right = 0 := hzero i
  symm
  refine extensionality ((pow_left _ _).trans (hkill i).1)
    ((pow_right _ _).trans (hkill i).2) ?_
  rw [pow_center,hdiag,smul_zero,add_zero]
  change W.deg i • Additive.ofMul (b i) = Additive.ofMul (U.J (topPower W i))
  rw [← ofMul_pow,hr]

end IU1639.NamedGroup.Middle
