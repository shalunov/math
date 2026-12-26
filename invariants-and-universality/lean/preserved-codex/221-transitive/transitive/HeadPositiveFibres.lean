import HeadAveraging

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}
open RawBudgetGame (tapePrefix rawCylinder)
open IU821Internal (Basis basicOpen opensCode wordCode openSequence)
open ClassHitTests (rawXor rawXor_add_cancel rawXor_translate_cont)
open IU821Internal (Piece Works onSet omitSet yesSet IFun IPred tiny)
open RawBudgetGame (Word)
open Filter Topology

theorem closed_positive (Z : TransitiveZF M) (P : ℕ → Tape → Prop)
    (d : D ((N Z).prod (Box.real Z)) (fun a => P a.1 a.2.val))
    (move : ∀ k x y, P k x → Agree k x y → P k y)
    (mass : fairHaar {x | ∀ k, ¬ P k x} ≠ 0) :
    PositiveOn Z (fun r => ∀ k, ¬ P k r.val) := by
  let B := Box.real Z
  let E := fun _ : ℕ => {x : Tape | ∃ k, P k x}
  let H := (N Z).prod (N Z)
  have h := d.comp (r:=fun t : (ℕ × ℕ) × R M => (t.1.2,t.2))
    (((Num.last (N Z)).v.up B).pairing (V.snd H B))
  obtain ⟨A,hA,ea⟩ := test_language Z E (fun _ => P) h (fun _ _ => Iff.rfl) (fun _ => move)
  have q : IPred (asZF Z) (fun p : ℕ × Word => A p.1 p.2) := ⟨hA⟩
  have c := q.pull ((IFun.const (asZF Z) (ℕ × Word) (0:ℕ)).zip (IFun.snd (asZF Z) ℕ Word))
  have e : (basicOpen (A 0))ᶜ = {x | ∀ k, ¬ P k x} := by
    rw [← ea]
    ext x
    simp [E]
  refine ⟨A 0,c.mem,by rwa [e],?_⟩
  intro r hr
  have hx : r.val ∈ (basicOpen (A 0))ᶜ := hr
  rw [e] at hx
  exact hx

theorem codeOffset (p : ℕ) {r t : α → Tape}
    (hr : V T (fun a => IU1082.real (r a))) (ht : V T (fun a => IU1082.real (t a))) :
    V T (fun a => IU1082.real (offset p (r a) (t a))) :=
  blend_code (maskRows p) (codeFlip hr (Num.const p)) ht

theorem offset_agree (p : ℕ) {k : ℕ} {x y u v : Tape} (a : Agree k x y) (b : Agree k u v) :
    Agree k (offset p x u) (offset p y v) :=
  blend_agree _ (xor_agree (agree_self _ _) a) b

namespace Window
variable (W : Window Z)

def screen (n p : ℕ) (x : Tape) (k : ℕ) := {y : Tape | ¬ W.reject n k x (offset p x y)}

theorem screen_closed (n p : ℕ) (x : Tape) (k : ℕ) : IsClopen (W.screen n p x k) :=
  clopen_local k fun _ _ h a t => h (W.reject_grows t le_rfl (agree_self _ _)
    (offset_agree p (agree_self _ _) (agree_symm a)))

theorem screen_limit (n p : ℕ) (x : Tape) :
    Tendsto (fun k => fairHaar (W.screen n p x k)) atTop (𝓝 (fairHaar (W.Rel n p x))) := by
  have anti : Antitone (W.screen n p x) := fun _ _ le _ h t =>
    h (W.reject_grows t le (agree_self _ _) (agree_self _ _))
  have eq : W.Rel n p x = ⋂ k, W.screen n p x k := by ext; rw [mem_iInter]; rfl
  rw [eq]
  exact tendsto_measure_iInter_atTop
    (fun i => (W.screen_closed n p x i).1.measurableSet.nullMeasurableSet) anti
    ⟨0,measure_ne_top _ _⟩

theorem screen_code (n p b : ℕ) :
    D ((N Z).prod (Box.real Z))
      (fun a => fairHaar (W.screen n p a.2.val a.1) ≤ tiny b) := by
  let B := Box.real Z
  let G := (N Z).prod B
  let H := G.prod (N Z)
  have k : Num (H.prod B) (fun t => t.1.1.1) := ((V.fst (N Z) B).up (N Z)).up B
  have x : V (H.prod B) (fun t => IU1082.real t.1.1.2.val) := ((V.snd (N Z) B).up (N Z)).up B
  have y : V (H.prod B) (fun t => IU1082.real t.2.val) := V.snd H B
  have t := W.reject_code x (codeOffset p x y) (Num.const n) k
  have ban := codeBan (z:=Prod.snd) (Num.const b) ((Num.last G).up B) y
  apply (D.some (N Z) (D.each B (t.not.imp ban))).congr
  intro a
  exact (small_clopen Z (W.screen_closed n p a.2.val a.1) b).symm

def Heavy (n p b : ℕ) (x : Tape) := ∀ k, ¬ fairHaar (W.screen n p x k) ≤ tiny b

theorem some_heavy {n p : ℕ}
    (h : (∫⁻ x, fairHaar (W.Rel n p x) ∂fairHaar) ≠ 0) :
    ∃ b, fairHaar {x | W.Heavy n p b x} ≠ 0 := by
  by_contra! null
  have z : fairHaar (⋃ b : ℕ, {x | W.Heavy n p b x}) = 0 := measure_iUnion_null null
  have ae : ∀ᵐ x ∂fairHaar, fairHaar (W.Rel n p x) = 0 := by
    apply ae_iff.mpr
    refine measure_mono_null ?_ z
    intro x hx
    obtain ⟨b,hb⟩ := ENNReal.exists_inv_two_pow_lt (show fairHaar (W.Rel n p x) ≠ 0 from hx)
    refine mem_iUnion.mpr ⟨b,fun k le => hb.not_ge ?_⟩
    exact (measure_mono (show W.Rel n p x ⊆ W.screen n p x k from fun _ t => t k)).trans le
  exact h ((lintegral_congr_ae ae).trans (by simp))

theorem positive_bond {n p : ℕ}
    (h : (∫⁻ x, fairHaar (W.Rel n p x) ∂fairHaar) ≠ 0) :
    PositiveOn Z (fun x => PositiveOn Z (fun y => W.Bond n x.val (offset p x.val y.val))) := by
  obtain ⟨b,hb⟩ := W.some_heavy h
  have pos : PositiveOn Z (fun x => W.Heavy n p b x.val) := by
    apply closed_positive Z (fun k x => fairHaar (W.screen n p x k) ≤ tiny b)
      (W.screen_code n p b) _ hb
    intro k x y le a
    exact (measure_mono (show W.screen n p y k ⊆ W.screen n p x k from
      fun _ m t => m (W.reject_grows t le_rfl a (offset_agree p a (agree_self _ _))))).trans le
  apply positive_mono pos
  intro r hr
  have le : tiny b ≤ fairHaar (W.Rel n p r.val) :=
    ge_of_tendsto' (W.screen_limit _ _ _) fun k => (lt_of_not_ge (hr k)).le
  have mass := (IU821Internal.tiny_pos b).trans_le le
  have a : V ((N Z).prod (Box.real Z)) (fun _ => IU1082.real r.val) := V.const r.property
  have t : V ((N Z).prod (Box.real Z)) (fun u => IU1082.real u.2.val) := V.snd _ _
  have k : Num ((N Z).prod (Box.real Z)) (fun u => u.1) := V.fst _ _
  exact closed_positive Z (fun j y => W.reject n j r.val (offset p r.val y))
    (W.reject_code a (codeOffset p a t) (Num.const n) k)
    (fun _ _ _ u e => W.reject_grows u le_rfl (agree_self _ _) (offset_agree p (agree_self _ _) e))
    mass.ne'

end Window
end InternalRHead
