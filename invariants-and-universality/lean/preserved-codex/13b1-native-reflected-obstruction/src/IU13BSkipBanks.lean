import IU13BSkipEvaluator

import WeftAssignmentLaw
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

def DataAt (g : Generic (tripleOrder A₀) G)
    (l : Inclusion (Ext (factor_first g)) W') (X : V.obj) :=
  ∃ π A L R f K i u D t, Grid V π ∧ Loom.Circuit V A L R f ∧ V.mem i A ∧
    Loom.constraints V D ∧ V.Map u (C V) D ∧ Loom.compiled V A L K π i u ∧
    ∃ n m, Loom.signBank (factor_first g) X D u n m ∧
      Loom.bothSigns W' (l.j n) (l.j m) t W'.omega

theorem actual_bank (g : Generic (tripleOrder A₀) G)
    (o : e.j V.omegaOne = W'.omegaOne) (h : AssignmentTrace e g X U₂)
    (l : Inclusion (Ext (factor_first g)) W') (r : ∀ i, l.j (ck (factor_first g) i) = e.j i) :
    DataAt g l X := by
  obtain ⟨π,A,L,R,f,K,i,u,D,t,d,a,m,w,b,c,k,v⟩ := actual_evaluator g o h
  obtain ⟨n,z,x⟩ := Loom.sign_bank (factor_first g) w X u
  exact ⟨π,A,L,R,f,K,i,u,D,t,d,a,m,w,b,c,n,z,x,
    (Loom.assignment_law (factor_first g) b x e l r t).mpr ⟨k,v⟩⟩

theorem same_banks (g : Generic (tripleOrder A₀) G) (ft : FactorTower e A₀ g)
    (o : e.j V.omegaOne = W'.omegaOne)
    (tp : ∀ U, W'.mem U t₂ ↔ CantorOpen W' U) (gen : Generated W' (C W') t₂ B₂)
    (both : JointTrace W' B₂ A₂ D₂)
    (left : ∀ x y, real V x → real V y → (W'.atPair A₂ (e.j x) (e.j y) ↔ V.atPair X x y))
    (right : ∀ x y, real V x → real V y → (W'.atPair D₂ (e.j x) (e.j y) ↔ V.atPair Y x y)) :
    ∃ l : Inclusion (Ext (factor_first g)) W',
      (∀ i, l.j (ck (factor_first g) i) = e.j i) ∧ DataAt g l X ∧ DataAt g l Y := by
  obtain ⟨_,_,_,a,b⟩ := signed_events g ft tp gen both left right
  obtain ⟨l,r,_⟩ := ft
  exact ⟨l,r,actual_bank g o a l r,actual_bank g o b l r⟩

end IU13B1.Skipped
