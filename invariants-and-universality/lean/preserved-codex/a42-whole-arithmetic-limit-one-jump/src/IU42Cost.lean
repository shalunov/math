/-
The actual Borel bounded-difference map used in the comparison.
Only the bases of the countably many cones are joined.
-/
import IU42Borel

open Set MeasureTheory
set_option autoImplicit false
noncomputable section
namespace IUA42

def OnCone (P : Tape → Prop) : Prop := ∃ a, ∀ x, Red a x → P x
def MartinLE (G H : Tape → Tape) : Prop := OnCone fun x => Red (G x) (H x)
def MartinLT (G H : Tape → Tape) : Prop := MartinLE G H ∧ ¬ MartinLE H G
def Invariant (F : Tape → Tape) : Prop := ∀ ⦃x u⦄, Same x u → Same (F x) (F u)
def FiniteAbove (F : Tape → Tape) (a : Tape) : Prop :=
  ∀ x, Red a x → ∀ n, Red (iter n x) (F x)

def Near (c : ℕ) (m n : ℕ) : Prop := m ≤ n+c ∧ n ≤ m+c
def BoundedDiff (h : Tape → SeqNat) : Prop :=
  ∀ ⦃x u⦄, Same x u → ∃ c, ∀ n, Near c (h x n) (h u n)

theorem Near.symm {c m n : ℕ} (h : Near c m n) : Near c n m := ⟨h.2,h.1⟩
theorem Near.mono {c d m n : ℕ} (h : Near c m n) (hd : c ≤ d) : Near d m n :=
  ⟨le_trans h.1 (Nat.add_le_add_left hd _),le_trans h.2 (Nat.add_le_add_left hd _)⟩

theorem upper (f : ℕ → Tape) : ∃ d, ∀ n, Red (f n) d := by
  let d : Tape := fun i => f i.unpair.1 i.unpair.2
  refine ⟨d,fun n => redBit ?_⟩
  have h := (readBit (red_refl d)).comp (Primrec₂.natPair.comp (.const n) .id).computableIn
  exact h.of_eq fun k => by simp [d]

theorem upper_countable {ι : Type} [Countable ι] (f : ι → Tape) : ∃ d, ∀ i, Red (f i) d := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat ι
  let s := Function.extend e f (fun _ => fun _ => false)
  obtain ⟨d,hd⟩ := upper s
  exact ⟨d,fun i => by simpa [s,Function.Injective.extend_apply he] using hd (e i)⟩

theorem upper2 (a b : Tape) : ∃ d, Red a d ∧ Red b d := by
  obtain ⟨d,hd⟩ := upper (fun n => if n = 0 then a else b)
  exact ⟨d,by simpa using hd 0,by simpa using hd 1⟩

theorem OnCone.and {P Q : Tape → Prop} (hp : OnCone P) (hq : OnCone Q) :
    OnCone fun x => P x ∧ Q x := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  obtain ⟨d,hd,he⟩ := upper2 a b
  exact ⟨d,fun x hx => ⟨ha x (red_trans hd hx),hb x (red_trans he hx)⟩⟩

theorem OnCone.imp {P Q : Tape → Prop} (hp : OnCone P) (h : ∀ x, P x → Q x) : OnCone Q :=
  let ⟨a,ha⟩ := hp
  ⟨a,fun x hx => h x (ha x hx)⟩

theorem OnCone.nonempty {P : Tape → Prop} (hp : OnCone P) : ∃ x, P x :=
  let ⟨a,ha⟩ := hp
  ⟨a,ha a (red_refl a)⟩

theorem finite_base {F : Tape → Tape} (h : ∀ n, MartinLE (iter n) F) :
    ∃ d, FiniteAbove F d := by
  unfold MartinLE OnCone at h
  choose b hb using h
  obtain ⟨d,hd⟩ := upper b
  exact ⟨d,fun x hx n => hb n x (red_trans (hd n) hx)⟩

namespace FiniteAbove
variable {F : Tape → Tape} {a : Tape} (H : FiniteAbove F a)

theorem can (H : FiniteAbove F a) (x : Tape) (n : ℕ) :
    ∃ b, Red a x → Eligible x (F x) n b := by
  by_cases hx : Red a x
  · obtain ⟨b,hb⟩ := has_description (H x hx) n
    exact ⟨b,fun _ => hb⟩
  · exact ⟨0,fun h => False.elim (hx h)⟩

open Classical in
def cost (H : FiniteAbove F a) (x : Tape) (n : ℕ) := Nat.find (H.can x n)

theorem least (H : FiniteAbove F a) (x : Tape) (n b : ℕ)
    (h : Red a x → Eligible x (F x) n b) : H.cost x n ≤ b := by
  classical
  exact Nat.find_min' (H.can x n) h

theorem off (H : FiniteAbove F a) {x : Tape} (hx : ¬ Red a x) (n : ℕ) : H.cost x n = 0 :=
  Nat.eq_zero_of_le_zero (H.least x n 0 fun h => False.elim (hx h))

theorem attains (H : FiniteAbove F a) {x : Tape} (hx : Red a x) (n : ℕ) :
    Eligible x (F x) n (H.cost x n) := by
  classical
  exact Nat.find_spec (H.can x n) hx

theorem cost_borel (H : FiniteAbove F a) (hF : Measurable F) : Measurable H.cost := by
  classical
  refine Measurable.of_eval fun n => measurable_find (fun x => H.can x n) ?_
  intro b
  exact (measurable_red measurable_const measurable_id).imp (measurable_eligible hF n b)

theorem one_side (H : FiniteAbove F a) (hF : Invariant F) {x u : Tape} (hu : Same x u) :
    ∃ c, ∀ n, H.cost x n ≤ H.cost u n + c := by
  by_cases hx : Red a x
  · have hax := H x hx 0
    obtain ⟨c,hc⟩ := transport hu.1 (hF hu).2 hax
    exact ⟨c,fun n => H.least x n _ (fun _ =>
      hc n _ (H.attains (red_trans hx hu.1) n))⟩
  · exact ⟨0,fun n => by simp [H.off hx n]⟩

theorem cost_bounded (H : FiniteAbove F a) (hF : Invariant F) : BoundedDiff H.cost := by
  intro x u hu
  obtain ⟨c,hc⟩ := H.one_side hF hu
  obtain ⟨d,hd⟩ := H.one_side hF (show Same u x from ⟨hu.2,hu.1⟩)
  refine ⟨c+d,fun n => ?_⟩
  have h₁ := hc n
  have h₂ := hd n
  unfold Near
  omega

end FiniteAbove

theorem add_finite {u b : SeqNat} (h : Late fun n => u n ≤ b n) :
    ∃ c, ∀ n, u n ≤ b n+c := by
  obtain ⟨k,hk⟩ := h
  have hb (m : ℕ) : ∃ c, ∀ n < m, u n ≤ c := by
    induction m with
    | zero => exact ⟨0,fun n hn => False.elim (Nat.not_lt_zero n hn)⟩
    | succ m ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨c+u m,fun n hn => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hl|rfl
      · exact le_trans (hc n hl) (Nat.le_add_right _ _)
      · exact Nat.le_add_left _ _
  obtain ⟨c,hc⟩ := hb k
  refine ⟨c,fun n => ?_⟩
  rcases lt_or_ge n k with hl|hl
  · exact le_trans (hc n hl) (Nat.le_add_left _ _)
  · exact le_trans (hk n hl) (Nat.le_add_right _ _)

theorem FiniteAbove.point {F : Tape → Tape} {a x : Tape} (H : FiniteAbove F a) (hx : Red a x)
    {b : SeqNat} (hb : ComputableIn (bits x) b) (hh : Late fun n => H.cost x n ≤ b n) :
    Trace x (F x) := by
  obtain ⟨c,hc⟩ := add_finite hh
  have hxy : Red x (F x) := H x hx 0
  have hu := Primrec.nat_add.computableIn₂.comp (lower hxy hb) (Primrec.const c).computableIn
  exact trace_of_lengths hxy hu fun n => (H.attains hx n).mono (hc n)

end IUA42
