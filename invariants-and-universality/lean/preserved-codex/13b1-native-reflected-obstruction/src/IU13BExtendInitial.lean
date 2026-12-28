import IU13BExtendBlocks

namespace IU13B1.CrossCut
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
open IU13B1.Skipped
variable {F₁ G₁ F₂ G₂ F₃ G₃ F₄ G₄ : V.obj → V.obj}
variable {y₁ y₂ z₁ z₂ z₃ z₄ : Γ → V.obj}
variable {F₅ F₆ F₇ : V.obj → V.obj}
variable {α : Type}

theorem at_empty (sys : System V P L T D φ ψ) :
    ∃ Q R, ∃ s : Cross.Stage V P L T D Q R V.empty,
      ∃ X Y U H, Mounted s X Y U H := by
  have h := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ V.laws.omegaOne_spec.2.1
  have m := V.laws.omegaTwo_spec.1.1.1 _ h _ V.laws.infinity.1.1
  obtain ⟨Q,c⟩ := cut_exists V P V.empty
  obtain ⟨R,d⟩ := cut_exists V P (V.succ V.empty)
  exact ⟨Q,R,mount sys m c d⟩

theorem actual_tables (sys : System V P L T D φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) G)
    {A' B' D' t' : (extension M g).obj}
    (tp : ∀ U, (extension M g).mem U t' ↔ CantorOpen (extension M g) U)
    (gen : Generated (extension M g) (C (extension M g)) t' B')
    (both : JointTrace (extension M g) B' A' D')
    (fs : Findings sys M g A' D') :
    ∃ a Q R, ∃ s : Cross.Stage V P L T D Q R a,
      ∃ j : Inclusion (s.world g) (extension M g),
        (∀ i, j.j ((checkInclusion s.site (s.before g)).j i) = (checkInclusion M g).j i) ∧
        ∃ W : Stock (s.world g), ∃ z : Generic (tripleOrder W) (s.active g W),
          DyadicTables T D a s.site (s.before g) W ∧
          ∃ l : Inclusion (Ext (factor_first z)) (extension M g),
            (∀ i, l.j (ck (factor_first z) i) = j.j i) ∧
            ∃ X Y, Loom.vertical (s.world g) X ∧ Loom.vertical (s.world g) Y ∧
              DataAt z l X ∧ DataAt z l Y ∧
              ¬(SigmaTwo (s.world g) X ∧ SigmaTwo (s.world g) Y) := by
  obtain ⟨a,Q,R,_,_,s,_,_,_,_,mount,j,k,W,z,_,_,ft,_,_,_,X,Y,o,b,_,_,_,u,v,x,y,_,_,bad,_⟩ := fs
  obtain ⟨law,left,right,l,e,d,f⟩ := at_world sys s M g j k z mount ft tp gen both o b u v x y
  exact ⟨_,_,_,s,j,k,W,z,law,l,e,X,Y,left,right,d,f,bad⟩

end IU13B1.CrossCut
