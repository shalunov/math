import IU13BSkipLabels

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

theorem ScanTest.imp (a : ScanTest V ρ₀ U₀) (b : ScanTest V ρ₀ V₀) :
    ScanTest V ρ₀ (fun u r => U₀ u r → V₀ u r) := by
  obtain ⟨s,f,p,l,h⟩ := a
  obtain ⟨t,g,q,m,e⟩ := b
  let k := fun (n : Nat) => if n % 2 = 0 then f (n / 2) else g (n / 2)
  let i := push 0 (fun n => 2*n+1)
  let j := push 0 (fun n => 2*n+2)
  refine ⟨fun u => (s u).imp (t u),k,(IU11121.Extension.rename i p).imp
    (IU11121.Extension.rename j q),?_,?_⟩
  · intro n
    unfold k
    split
    · apply l
    apply m
  intro u r
  have li : push r (fun n => k n u) ∘ i = push r (fun n => f n u) := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change k (2*n) u = f n u
      simp only [k,show (2*n)%2 = 0 by omega,show 2*n/2 = n by omega,ite_true]
  have lj : push r (fun n => k n u) ∘ j = push r (fun n => g n u) := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change k (2*n+1) u = g n u
      simp only [k,show (2*n+1)%2 ≠ 0 by omega,show (2*n+1)/2 = n by omega,ite_false]
  rw [Formula.holds,IU11121.Extension.renamed,IU11121.Extension.renamed,li,lj,h,e]

theorem ScanTest.neg (a : ScanTest V ρ₀ U₀) :
    ScanTest V ρ₀ (fun u r => ¬ U₀ u r) := a.imp (.constant V ρ₀ False)

theorem ScanTest.both (a : ScanTest V ρ₀ U₀) (b : ScanTest V ρ₀ V₀) :
    ScanTest V ρ₀ (fun u r => U₀ u r ∧ V₀ u r) :=
  (a.imp b.neg).neg.iff_of fun _ _ => by simp

theorem ScanTest.either (a : ScanTest V ρ₀ U₀) (b : ScanTest V ρ₀ V₀) :
    ScanTest V ρ₀ (fun u r => U₀ u r ∨ V₀ u r) :=
  (a.neg.imp b).iff_of fun _ _ => or_iff_not_imp_left.symm

theorem ScanTest.equiv (a : ScanTest V ρ₀ U₀) (b : ScanTest V ρ₀ V₀) :
    ScanTest V ρ₀ (fun u r => U₀ u r ↔ V₀ u r) :=
  ((a.imp b).both (b.imp a)).iff_of fun _ _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem Label.pop {k : V.obj × Γ → V.obj}
    (a : Label (V := V) (moreRow (V := V) ρ₀) k) :
    ∃ (b : Bool) (g : Γ → V.obj), Label (V := V) ρ₀ g ∧
      ∀ i u, (if b then i else g u) = k (i,u) := by
  rcases a with ⟨_|n,h⟩|⟨c,h⟩
  · exact ⟨true,fun _ => V.empty,Label.fixed _,fun i u => h (i,u)⟩
  · exact ⟨false,fun u => ρ₀ u n,.inl ⟨_,fun _ => rfl⟩,fun i u => h (i,u)⟩
  exact ⟨false,fun _ => c,Label.fixed _,fun i u => h (i,u)⟩

end IU13B1.Skipped
