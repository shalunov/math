import IU13BSkipQuantified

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
variable {d₀' : Nat} {ρ₁ : Δ → Nat → V.obj} {σ₁ : Δ → Γ}

theorem ScanTest.table {P : V.obj → V.obj → Prop}
    (q : ScanTest V (fun i _ => i) P) : ∃ R, V.Rel V.omega (C V) R P := by
  obtain ⟨_,k,φ,h,e⟩ := q
  have tag (n) : ∃ (b : Bool) (v : V.obj), ∀ i, (if b then i else v) = k n i := by
    rcases h n with ⟨_,w⟩|⟨x,w⟩
    · exact ⟨true,V.empty,w⟩
    exact ⟨false,x,w⟩
  choose b v t using tag
  obtain ⟨R,r⟩ := V.relate V.omega (C V) v (fun s =>
    φ.holds V.mem (push (s 1) (fun j => if b j then s 0 else s (j+2)))) (by
      let idx := push 1 (fun j => if b j then 0 else j+5)
      refine ⟨IU11121.Extension.rename idx φ,fun s => ?_⟩
      rw [IU11121.Extension.renamed]
      have o : s ∘ idx = push (s 1) (fun j => if b j then s 0 else s (j+5)) := by
        funext n
        cases n with
        | zero => rfl
        | succ j => cases a : b j <;> simp only [Function.comp_apply,idx,push,a,Bool.false_eq_true,ite_false,ite_true]
      rw [o]
      rfl)
  refine ⟨R,r.1,fun i x hi hx => (r.2 i x hi hx).trans ?_⟩
  change φ.holds V.mem (push x (fun j => if b j then i else v j)) ↔ P i x
  rw [show (fun j => if b j then i else v j) = fun j => k j i from funext (fun j => t j i)]
  exact e i x

theorem Register.map {F : V.obj → V.obj} (f : Register V F) :
    ∃ u, BorelMap V u ∧ ∀ r, real V r → V.app u r = F r := by
  have test : ScanTest V (fun i _ => i) (fun i r => V.mem i (F r)) :=
    f.2 (.inl ⟨0,fun _ => rfl⟩)
  obtain ⟨R,t⟩ := test.table
  obtain ⟨_,d⟩ := V.relate (C V) (C V) (push R (V.env V.omega))
    (fun s => ∀ i, V.mem i (s 3) → (V.mem i (s 1) ↔ V.atPair (s 2) i (s 0))) (by int16410)
  change V.Rel (C V) (C V) _ (fun r z => ∀ i, V.mem i V.omega → (V.mem i z ↔ V.atPair R i r)) at d
  obtain ⟨u,a,e⟩ := select d (fun r m => ⟨_,f.1 r,fun i n => (t.2 i r n m).symm⟩)
  have w (r) (h : real V r) : V.app u r = F r :=
    Wadge.real_ext (a.2 _ h).1 (f.1 _) fun i k => (e r h _ k).trans (t.2 i r k h)
  refine ⟨u,borel_map ⟨a,?_⟩,w⟩
  exact fun i _ => (test.1 i).agree fun r h => by rw [w r h]

end IU13B1.Skipped
