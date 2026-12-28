import IU13BSkipBoolean

namespace IU13B1.Skipped
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

open IU13B1.HullDecisions IU13B1.Motion
variable {A₀ : Stock V} {C' a' p' q' : V.obj}

open IU13B.ModelBT.Wadge.Rank
variable {A₂ B₂ C₂ D₂ X₂ Y₂ t₂ U₂ P₂ L₂ T₂ : W'.obj} {e : Inclusion V W'}

variable {g : V.obj}

variable {Γ Δ : Type} {ρ₀ : Γ → Nat → V.obj}
variable {U₀ V₀ W₀ : Γ → V.obj → Prop} {I₀ J₁ K₀ : Γ → V.obj}

theorem ScanTest.all {P : Γ → V.obj → V.obj → Prop}
    (a : ScanTest V (moreRow (V := V) ρ₀) (fun u r => P u.2 r u.1)) :
    ScanTest V ρ₀ (fun u r => ∀ i, V.mem i V.omega → P u r i) := by
  obtain ⟨ev,k,φ,h,eq⟩ := a
  choose b g l m using fun j => (h j).pop
  have row (i : V.obj) (u) : (fun j => if b j then i else g j u) = (fun j => k j (i,u)) :=
    funext (fun j => m j i u)
  constructor
  · intro u
    let p := fun (s : Nat → V.obj) =>
      φ.holds V.mem (push (s 1) (fun j => if b j then s 0 else s (j+2)))
    obtain ⟨R,t⟩ := V.relate V.omega (C V) (fun j => g j u) p (by
      let idx := push 1 (fun j => if b j then 0 else j+5)
      refine ⟨IU11121.Extension.rename idx φ,fun s => ?_⟩
      rw [IU11121.Extension.renamed]
      have v : s ∘ idx = push (s 1) (fun j => if b j then s 0 else s (j+5)) := by
        funext n
        cases n with
        | zero => rfl
        | succ j => cases t : b j <;> simp only [Function.comp_apply,idx,push,t,Bool.false_eq_true,ite_false,ite_true]
      rw [v]
      rfl)
    have d : V.Rel V.omega (C V) R (fun i r => P u r i) := by
      refine ⟨t.1,fun i r hi hr => (t.2 i r hi hr).trans ?_⟩
      change φ.holds V.mem (push r (fun j => if b j then i else g j u)) ↔ P u r i
      rw [row]
      exact eq (i,u) r
    exact event_all d (fun i _ => ev (i,u))
  let idx := push 1 (fun j => if b j then 0 else j+3)
  let link := push (fun _ : Γ => V.omega) g
  refine ⟨link,Formula.all (.imp (.mem 0 2) (IU11121.Extension.rename idx φ)),?_,?_⟩
  · intro j
    cases j with
    | zero => exact Label.fixed _
    | succ n => exact l n
  intro u r
  rw [Formula.holds]
  refine forall_congr' fun i => ?_
  rw [Formula.holds,Formula.holds,IU11121.Extension.renamed]
  have v : (push i (push r (fun j => link j u))) ∘ idx =
      push r (fun j => if b j then i else g j u) := by
    funext n
    cases n with
    | zero => rfl
    | succ j => cases t : b j <;> simp only [Function.comp_apply,idx,link,push,t,Bool.false_eq_true,ite_false,ite_true]
  rw [v,row]
  exact imp_congr Iff.rfl (eq (i,u) r)

theorem ScanTest.some {P : Γ → V.obj → V.obj → Prop}
    (a : ScanTest V (moreRow (V := V) ρ₀) (fun u r => P u.2 r u.1)) :
    ScanTest V ρ₀ (fun u r => ∃ i, V.mem i V.omega ∧ P u r i) :=
  (ScanTest.all (P := fun u r i => ¬ P u r i) a.neg).neg.iff_of fun _ _ => by simp

end IU13B1.Skipped
