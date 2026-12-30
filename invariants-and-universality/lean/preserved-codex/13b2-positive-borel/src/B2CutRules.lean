import B2CutLogical
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {s₀ : SharpTruthFrame V X B} {g₀ : V.obj} {a₀ b₀ i₀ t₀ j₀ : Nat}

theorem cutProgram.logic (p : cutProgram V P e k) (s : markedFrame V s₀)
    (g : V.mem g₀ s₀.E) (i : Nat) (m : i ≠ 6) (n : i ≠ 5) :
    readsMark V e k s₀.S g₀ i ↔
    (∃ l r, (5,i,l) ∈ cutSlots ∧ (6,i,r) ∈ cutSlots ∧
      (readsMark V e k s₀.S g₀ l → readsMark V e k s₀.S g₀ r)) ∨
    ∃ j, (7,i,j) ∈ cutSlots ∧ ∀ x b, V.mem x X → V.mem b s₀.E →
      sharpAssignmentPush V g₀ b x → readsMark V e k s₀.S b j := by
  have d := (s₀.nodes _).mpr ⟨_,_,p.code s i,g,rfl⟩
  have no : ¬V.mem (V.ordered (sharpProgramCode V e k i) g₀) s₀.A := by
    intro j
    obtain ⟨_,_,_,a,t⟩ := (s₀.atomic _).mp j
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) a
    exact ((p.atomic s g i).mp t).elim (fun z => m z.1) (fun z => n z.1)
  unfold readsMark Sets.atPair
  rw [s₀.truth]
  exact (and_iff_right d).trans ((or_iff_right no).trans
    (or_congr (p.implication s g i) (p.quantifier s g i)))

theorem cutProgram.steps (p : cutProgram V P e k) (s : markedFrame V s₀)
    (g : V.mem g₀ s₀.E) :
    (readsMark V e k s₀.S g₀ 0 ↔ ∀ x b, V.mem x X → V.mem b s₀.E →
      sharpAssignmentPush V g₀ b x → readsMark V e k s₀.S b 1) ∧
    (readsMark V e k s₀.S g₀ 1 ↔ ¬readsMark V e k s₀.S g₀ 2) ∧
    (readsMark V e k s₀.S g₀ 2 ↔ ∀ x b, V.mem x X → V.mem b s₀.E →
      sharpAssignmentPush V g₀ b x → readsMark V e k s₀.S b 4) ∧
    (readsMark V e k s₀.S g₀ 4 ↔ V.mem (V.app g₀ V.empty) B →
      V.mem (V.app g₀ V.empty) (V.app g₀ (V.succ V.empty))) := by
  refine ⟨(p.logic s g 0 (by decide) (by decide)).trans ?_,
    (p.logic s g 1 (by decide) (by decide)).trans ?_,
    (p.logic s g 2 (by decide) (by decide)).trans ?_,
    (p.logic s g 4 (by decide) (by decide)).trans ?_⟩
  · simp [cutSlots]
  · simp [cutSlots,p.leaf s g 3 (by decide)]
  · simp [cutSlots]
  simp [cutSlots,p.leaf s g 5 (by decide),p.leaf s g 6 (by decide)]


end IU13B2.Dyadic.InternalTree.Loom
