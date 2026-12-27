import IUPrintedMissingFaceTables1794
import WNegative1796

/-! Coding a sequence of rational lower cuts by one element of the generic
power object. Indices are fixed ground arithmetic labels. World, Belongs,
and all equivalences of names come from the generic face-table model. -/
noncomputable section
namespace IU1796
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1794 IU1794.Extension
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}

theorem countably {A : Type} [Countable A] {P : Hull.{u} → A → Prop}
    (h : ∀ a, ∀ᶠ M in club, P M a) : ∀ᶠ M in club, ∀ a, P M a := by
  have e := each (fun M (i : ULift.{u} A) => P M i.down) (fun i => h i.down)
  exact e.mono fun _ f a => f ⟨a⟩

abbrev Table (B : Type u) := ℕ → ℚ → B

def index : N.{u} ≃ ℕ × ℚ := by
  let _ := Denumerable.ofEncodableOfInfinite (ℕ × ℚ)
  exact FixedCardinal.SectionHost.digits.trans (Denumerable.eqv _).symm

def nameOf (a : Table B) : Name B :=
  Power.bits (κ := ℵ₀) (fun i => a (index i).1 (index i).2)

def read (x : Name B) : Table B :=
  fun n q => mem (checked B (index.symm (n,q))) x

theorem read_nameOf (a : Table B) : read (nameOf a) = a := by
  funext n q
  simp only [read,nameOf,Power.mem_bits,Equiv.apply_symm_apply]

theorem in_power (G : Generic M B) (a : Table B) : In G (nameOf a) (Power.name B ℵ₀) := by
  unfold In nameOf
  rw [Power.mem_name,Power.bits_sub]
  exact G.top

def Reads (G : Generic M B) (a : Table B) (s : ℕ → ℝ) : Prop :=
  ∀ n q, G.holds (a n q) ↔ (q : ℝ) < s n

def Coded (G : Generic M B) (s : ℕ → ℝ) : Prop :=
  ∃ a : Table B, Has M a ∧ Reads G a s

def RealIn (G : Generic M B) (x : ℝ) : Prop := Coded G (fun _ => x)

def Internal (G : Generic M B) (s : ℕ → ℝ) : Prop :=
  ∃ x : Name B, Own M x ∧ In G x (Power.name B ℵ₀) ∧ Reads G (read x) s

def Slots (M : Hull.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Prop :=
  (∀ i : N.{u}, Has M i) ∧
  (∀ a : Table B, Has M a → Own M (nameOf a)) ∧
  (∀ x : Name B, Own M x → Has M (read x))

theorem slots : ∀ᶠ M in club, Slots M B := by
  let _ : Denumerable N.{u} := (denumerable_iff.mpr (mk_ord_toType _)).some
  filter_upwards [each (fun M (i : N.{u}) => Has M i) (fun i => has i),
    diagonalS (fun a : Table B => own (nameOf a)), diagonal (fun x : Name B => has (read x))]
    with M e f g
  exact ⟨e,f,g⟩

theorem coded_iff (h : Slots M B) (s : ℕ → ℝ) : Coded G s ↔ Internal G s := by
  constructor
  · rintro ⟨a,ha,hr⟩
    exact ⟨_,h.2.1 a ha,in_power G a,by rwa [read_nameOf]⟩
  · rintro ⟨x,hx,_,e⟩
    exact ⟨_,h.2.2 x hx,e⟩

variable {κ θ : Cardinal.{u}}
def Cells (h : Model G κ θ) (sl : Slots M B) (w : World G) (s : ℕ → ℝ) : Prop :=
  Belongs w (value G (Power.name B ℵ₀) h.reals.choose) ∧
  ∀ (n : ℕ) (q : ℚ),
    Belongs (value G (checked B (index.symm (n,q))) (h.omega.1 _ (sl.1 _))) w ↔ (q : ℝ) < s n

theorem cells_unique (h : Model G κ θ) (sl : Slots M B) {s : ℕ → ℝ} {w v : World G}
    (hw : Cells h sl w s) (hv : Cells h sl v s) : w = v := by
  induction w using Quotient.inductionOn with
  | _ x =>
    induction v using Quotient.inductionOn with
    | _ y =>
      apply value_eq.mpr
      apply (separates h.ext h.reals h.omega _ x.property hw.1 _ y.property hv.1).mpr
      ext i
      change In G (checked B i.val) x.val ↔ In G (checked B i.val) y.val
      have e := (hw.2 (index i.val).1 (index i.val).2).trans
        (hv.2 (index i.val).1 (index i.val).2).symm
      change In G (checked B (index.symm (index i.val))) x.val ↔
        In G (checked B (index.symm (index i.val))) y.val at e
      rwa [Equiv.symm_apply_apply] at e

theorem cells_iff (h : Model G κ θ) (sl : Slots M B) (s : ℕ → ℝ) :
    Coded G s ↔ ∃! w, Cells h sl w s := by
  rw [coded_iff sl]
  constructor
  · rintro ⟨x,hx,he,hr⟩
    exact ⟨value G x hx,⟨he,hr⟩,fun _ e => cells_unique h sl e ⟨he,hr⟩⟩
  · rintro ⟨w,hw,_⟩
    induction w using Quotient.inductionOn with
    | _ x => exact ⟨x.val,x.property,hw.1,hw.2⟩

theorem cells_le {h : Model G κ θ} {sl : Slots M B} {w v : World G}
    {s t : ℕ → ℝ} (hw : Cells h sl w s) (hv : Cells h sl v t) :
    (∀ n, s n ≤ t n) ↔ ∀ z, Belongs z w → Belongs z v := by
  constructor
  · intro e z hz
    have hmem := (h.reals.choose_spec.choose_spec w).mp hw.1 z hz
    induction z using Quotient.inductionOn with
    | _ a =>
      obtain ⟨i,hi⟩ := (h.omega.2 a.val a.property).mp hmem
      let n := (index i.val).1
      let q := (index i.val).2
      have eq : value G a.val a.property =
          value G (checked B (index.symm (n,q))) (h.omega.1 _ (sl.1 _)) := by
        apply value_eq.mpr
        change Same G a.val (checked B (index.symm (index i.val)))
        rwa [Equiv.symm_apply_apply]
      change Belongs (value G a.val a.property) w at hz
      change Belongs (value G a.val a.property) v
      rw [eq] at hz ⊢
      exact (hv.2 n q).mpr (((hw.2 n q).mp hz).trans_le (e n))
  · intro sub n
    exact le_of_forall_rat_lt_imp_le fun q hq =>
      ((hv.2 n q).mp (sub _ ((hw.2 n q).mpr hq))).le

end IU1796
