import RR.Prediction
import IUYuJoin
open Set MeasureTheory Encodable
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder rawCylinder_closed)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode rawCylinder_at)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
namespace LeastPredecessor.Upper
noncomputable section
local notation "R" => ActualTotalRecursiveIn
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {O : Set (ℕ →. ℕ)} {A B G V S x y z : Tape} {c d e : Expr}
  {a b f g l m n i v w t h : ℕ → ℕ}

/-- Uniform access to digits of a varying tape, including under bounded searches. -/
def Digits (O : Set (ℕ →. ℕ)) (X : ℕ → Tape) :=
  ∀ (a b : ℕ → ℕ), R O a → R O b → R O (fun j => tapeNat (X (a j)) (b j))

variable {X Y : ℕ → Tape}

theorem Digits.mask (ha : R O a) : Digits O (fun j => (a j).testBit) :=
  fun _ _ hf hi => digit_r (ha.comp hf) hi

theorem Digits.fixed (hx : R O (tapeNat x)) : Digits O (fun _ => x) :=
  fun _ _ _ hi => hx.comp hi

theorem Digits.sub (hx : Digits O X) (ha : R O a) : Digits O (X ∘ a) :=
  fun _ _ hf hi => hx _ _ (ha.comp hf) hi

theorem Digits.weave (hx : Digits O X) (hy : Digits O Y) :
    Digits O (fun j => join (X j, Y j)) := by
  intro a b ha hb
  have hd := (ActualTotalRecursiveIn.divideConst (base:=2) (by decide)).comp hb
  have hm := (ActualTotalRecursiveIn.modConst (base:=2) (by decide)).comp hb
  simp only [join,tapeNat,apply_ite Bool.toNat]
  exact hm.branchZero (hx _ _ ha hd) (hy _ _ ha hd)

def Agree (k : ℕ) (x y : Tape) := ∀ j < k, x j = y j

theorem Agree.symm {k : ℕ} (hu : Agree k x y) : Agree k y x :=
  fun j hj => (hu j hj).symm

theorem Agree.refl (k : ℕ) (x : Tape) : Agree k x x := fun _ _ => rfl

theorem Agree.cut {k d : ℕ} (hu : Agree k x y) (hle : d ≤ k) : Agree d x y :=
  fun j hj => hu j (hj.trans_le hle)

theorem Agree.trans {k : ℕ} (hu : Agree k x y) (hv : Agree k y z) : Agree k x z :=
  fun j hj => (hu j hj).trans (hv j hj)

theorem Agree.weave {x' y' : Tape} {k : ℕ} (hu : Agree k x y) (hv : Agree k x' y') :
    Agree k (join (x,x')) (join (y,y')) := by
  intro j hj
  have hh := lt_of_le_of_lt (Nat.div_le_self j 2) hj
  simp only [join, hu _ hh, hv _ hh]

theorem agree_cyl (x y : Tape) (k : ℕ) :
    y ∈ rawCylinder (tapePrefix x k) ↔ Agree k y x := by
  rw [rawCylinder_at]
  exact PiNat.mem_cylinder_iff

theorem bool_digit {b c : Bool} (e : b.toNat = c.toNat) : b = c := by
  cases b <;> cases c <;> simp_all

theorem agree_r (hn : R O n) (hx : Digits O X) (hy : Digits O Y) :
    Check O (fun j => Agree (n j) (X j) (Y j)) := by
  unfold Agree
  apply Check.all hn
  apply (Check.eq (hx _ _ .left .right) (hy _ _ .left .right)).congr
  exact fun _ => ⟨bool_digit,congrArg Bool.toNat⟩

theorem valid_r (hx : Digits O X) (ht : R O t) :
    Check O (fun j => Valid (X j) (t j)) := by
  let P (j b : ℕ) := Agree (t j) (X j) b.testBit ∧ Valid b.testBit (t j)
  have H : Check O (fun p => P p.unpair.1 p.unpair.2) :=
    (agree_r (ht.comp .left) (hx.sub .left) (Digits.mask .right)).and
      (valid_mask .right (ht.comp .left))
  apply (Check.ex (F:=P) (twoPow ht) H).congr
  intro j
  constructor
  · rintro ⟨b,_,he,hv⟩
    exact valid_transfer hv fun i hi => congrArg Bool.toNat (he i hi).symm
  intro hv
  obtain ⟨b,hb,he⟩ := bit_cover (X j) (t j)
  exact ⟨b,hb,fun i hi => (he i hi).symm,
    valid_transfer hv fun i hi => congrArg Bool.toNat (he i hi).symm⟩

/-- Deadline in the published finite-record enumeration. No totality hypothesis. -/
def out (c : Expr) (x : Tape) (h i v : ℕ) :=
  ∃ t < h, Valid x t ∧ row t (tag c) i v

def writes (c : Expr) (x : Tape) (h k : ℕ) (y : Tape) :=
  ∀ i < k, out c x h i (tapeNat y i)

def computes (c : Expr) (x y : Tape) :=
  ∀ i, Evaluates (tapeNat x) c i (tapeNat y i)

theorem out_r (c : Expr) (hx : Digits O X) (hh : R O h) (hi : R O i) (hv : R O v) :
    Check O (fun j => out c (X j) (h j) (i j) (v j)) := by
  unfold out
  apply Check.ex hh
  exact (valid_r (hx.sub .left) .right).and
    (check_row .right (.const _) (hi.comp .left) (hv.comp .left))

theorem writes_r (c : Expr) (hx : Digits O X) (hh : R O h) (hn : R O n)
    (hy : Digits O Y) : Check O (fun j => writes c (X j) (h j) (n j) (Y j)) := by
  unfold writes
  apply Check.all hn
  exact out_r c (hx.sub .left) (hh.comp .left) .right (hy _ _ .left .right)

variable {h k i v t : ℕ}
theorem out.eval (hu : out c x h i v) : Evaluates (tapeNat x) c i v := by
  obtain ⟨b,_,hs,hv⟩ := hu
  exact (records_exact _ _ _ _).mp ⟨b,hs,hv⟩

theorem out.localize (hu : out c x h i v) (he : Agree h x y) : out c y h i v := by
  obtain ⟨b,hb,hs,hv⟩ := hu
  exact ⟨b,hb,valid_transfer hs (fun j hj => congrArg Bool.toNat (he j (hj.trans hb))),hv⟩

theorem out.grow (hu : out c x h i v) (hle : h ≤ t) : out c x t i v := by
  obtain ⟨b,hb,hs,hv⟩ := hu
  exact ⟨b,hb.trans_le hle,hs,hv⟩

theorem writes.localize (hu : writes c x h k z) (he : Agree h x y) :
    writes c y h k z := fun j hj => (hu j hj).localize he

theorem writes.grow (hu : writes c x h k z) (hle : h ≤ t) :
    writes c x t k z := fun j hj => (hu j hj).grow hle

theorem writes.target (hu : writes c x h k y) (he : Agree k y z) :
    writes c x h k z := by
  intro j hj
  rw [show tapeNat z j = tapeNat y j from congrArg Bool.toNat (he j hj).symm]
  exact hu j hj

theorem writes.unique (hu : writes c x h k y) (hv : computes c x z) :
    Agree k y z := fun i hi => bool_digit (evaluates_unique (hu i hi).eval (hv i))

theorem writes_iff (c : Expr) (x : Tape) (k : ℕ) (y : Tape) :
    (∃ h, writes c x h k y) ↔ ∀ i < k, Evaluates (tapeNat x) c i (tapeNat y i) := by
  refine ⟨fun ⟨_,u⟩ i hi => (u i hi).eval,?_⟩
  induction k with
  | zero => exact fun _ => ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    intro u
    obtain ⟨h,w⟩ := ih fun i hi => u _ (by omega)
    obtain ⟨t,ht,hr⟩ := (records_exact _ _ _ _).mpr (u k (by omega))
    refine ⟨h+t+1,fun i hi => ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
    · exact ⟨t,by omega,ht,hr⟩
    exact (w i lt).grow (by omega)

theorem computes.prefix (hu : computes c x y) (k : ℕ) : ∃ h, writes c x h k y :=
  (writes_iff _ _ _ _).mpr fun i _ => hu i

theorem tiles_eq {P : Tape → Prop} (hP : Reads k P) :
    (tiles k P).carrier = {z | P z} := Set.ext (tiles_mem hP)

theorem tile_meas {P : Tape → Prop} (hP : Reads k P) : MeasurableSet {z | P z} := by
  rw [← tiles_eq hP,ClopenCode.carrier]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun w _ => (rawCylinder_closed w).measurableSet

theorem tile_value {P : Tape → Prop} (hP : Reads k P) :
    fairHaar.real {z | P z} = ((tiles k P).card : ℝ) / 2^k := by
  rw [← tiles_eq hP, tile_mass]

end
end LeastPredecessor.Upper
