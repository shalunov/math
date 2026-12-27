import CutOperations1796

/-! The represented cuts form an ordered subfield of the ambient reals.
Every field operation is obtained from the actual cut operations. -/
noncomputable section
namespace IU1796
open Cardinal Filter Topology IU1794.Extension
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}

theorem constant (x : ℝ) : ∀ᶠ M in club, ∀ G : Generic M B, RealIn G x := by
  let a : Table B := fun _ q => Ground ((q : ℝ) < x) B
  have h (q : ℚ) : ∀ᶠ M in club, ∀ G : Generic M B, G.holds (a 0 q) ↔ (q : ℝ) < x :=
    truth_ground _
  filter_upwards [has a,countably h] with M ha hm G
  exact ⟨a,ha,fun _ q => hm q G⟩

theorem ClosedAt.scalar {f : ℝ × ℝ → ℝ} (h : ClosedAt G f) {x y : ℝ}
    (hx : RealIn G x) (hy : RealIn G y) (hc : ContinuousAt f (x,y)) : RealIn G (f (x,y)) :=
  h _ _ hx hy (fun _ => hc)

def PowClosed (G : Generic M B) : Prop :=
  ∀ x y, Coded G x → Coded G y → (∀ n, 0 < y n) → Coded G (fun n => (x n) ^ (y n))

theorem powers : ∀ᶠ M in club, ∀ G : Generic M B, PowClosed G := by
  filter_upwards [closedAt (B := B) (fun z => z.1 ^ z.2)] with M h G x y hx hy pos
  exact h G x y hx hy fun n => Real.continuousAt_rpow _ (Or.inr (pos n))

theorem realField : ∀ᶠ M in club, ∀ G : Generic M B,
    ∃ F : Subfield ℝ, ∀ x : ℝ, x ∈ F ↔ RealIn G x := by
  filter_upwards [constant (B := B) 0,constant (B := B) 1,
    closedAt (B := B) (fun z => z.1 + z.2),closedAt (B := B) (fun z => z.1 * z.2),
    closedAt (B := B) (fun z => -z.1),closedAt (B := B) (fun z => z.1⁻¹)]
    with M z o a m n i G
  have hi (x : ℝ) (h : RealIn G x) : RealIn G x⁻¹ := by
    by_cases e : x = 0
    · rw [e,inv_zero]
      exact z G
    · exact (i G).scalar h h (continuousAt_fst.inv₀ e)
  let F : Subfield ℝ :=
    { carrier := {x | RealIn G x}
      zero_mem' := z G
      one_mem' := o G
      add_mem' := fun x y => (a G).scalar x y (continuousAt_fst.add continuousAt_snd)
      neg_mem' := fun x => (n G).scalar x x continuousAt_fst.neg
      mul_mem' := fun x y => (m G).scalar x y (continuousAt_fst.mul continuousAt_snd)
      inv_mem' := hi }
  exact ⟨F,fun _ => Iff.rfl⟩

variable {F : Subfield ℝ} {κ θ : Cardinal.{u}}
open Cardinal

def ScalarCode (h : Model G κ θ) (sl : Slots M B) (x : F) (w : World G) :=
  Cells h sl w (fun _ => x.val)

theorem scalar_iff (h : Model G κ θ) (sl : Slots M B)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (x : ℝ) :
    x ∈ F ↔ ∃! w, Cells h sl w (fun _ => x) :=
  (hf x).trans (cells_iff h sl _)

def repr (h : Model G κ θ) (sl : Slots M B)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (x : F) : World G :=
  ((scalar_iff h sl hf x.val).mp x.property).exists.choose

theorem reads_repr (h : Model G κ θ) (sl : Slots M B)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (x : F) : ScalarCode h sl x (repr h sl hf x) :=
  ((scalar_iff h sl hf x.val).mp x.property).exists.choose_spec

theorem order_repr (h : Model G κ θ) (sl : Slots M B)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (x y : F) :
    x ≤ y ↔ ∀ z, Belongs z (repr h sl hf x) → Belongs z (repr h sl hf y) := by
  rw [← cells_le (reads_repr h sl hf x) (reads_repr h sl hf y)]
  exact ⟨fun h _ => h,fun h => h 0⟩

theorem inj_repr (h : Model G κ θ) (sl : Slots M B)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) : Function.Injective (repr h sl hf) := by
  intro x y e
  apply le_antisymm
  · exact (order_repr h sl hf x y).mpr fun _ hz => e ▸ hz
  · exact (order_repr h sl hf y x).mpr fun _ hz => e.symm ▸ hz

def expPower (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pow : PowClosed G)
    (x p : F) (hp : 0 < p) : F :=
  ⟨x.val ^ p.val,(hf _).mpr (pow _ _ ((hf _).mp x.property)
    ((hf _).mp p.property) (fun _ => hp))⟩

theorem abs_repr (h : Model G κ θ) (sl : Slots M B)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (x : F) :
    Cells h sl (repr h sl hf |x|) (fun _ => |x.val|) := by
  have e : (|x| : F).val = |x.val| := by
    rcases le_total 0 x with pos | neg
    · rw [abs_of_nonneg pos,abs_of_nonneg (show 0 ≤ x.val from pos)]
    · rw [abs_of_nonpos neg,abs_of_nonpos (show x.val ≤ 0 from neg)]
      rfl
  rw [← e]
  exact reads_repr h sl hf _

end IU1796
