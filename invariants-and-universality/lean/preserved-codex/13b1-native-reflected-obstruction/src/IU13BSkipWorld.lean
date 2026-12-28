import IU13BSkipBanks

import WeftColumnCode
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

theorem vertical {X : V.obj} (top : ∀ U, V.mem U t ↔ CantorOpen V U)
    (b : Generated V (C V) t B) (s : Sections V (C V) B X) : Loom.vertical V X := by
  intro x m
  obtain ⟨_,a,v⟩ := s _ m
  exact ⟨_,(borel_equiv top b).mp a,fun y i => (v y).trans (and_iff_right i)⟩

theorem at_world (sys : System V P L T D φ ψ)
    (s : Cross.Stage V P L T D Q R a)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) G)
    (j : Inclusion (s.world g) (extension M g))
    (k₀ : ∀ x, j.j ((checkInclusion s.site (s.before g)).j x) = (checkInclusion M g).j x)
    {W : Stock (s.world g)} (z : Generic (tripleOrder W) (s.active g W))
    (m : Mounted s X Y U H) (ft : FactorTower j W z)
    {A' B' D' t' : (extension M g).obj} {x y c t₀ : (s.world g).obj}
    (tp : ∀ U, (extension M g).mem U t' ↔ CantorOpen (extension M g) U)
    (gen : Generated (extension M g) (C (extension M g)) t' B')
    (both : JointTrace (extension M g) B' A' D')
    (op : ∀ U, (s.world g).mem U t₀ ↔ CantorOpen (s.world g) U)
    (bc : Generated (s.world g) (C (s.world g)) t₀ c)
    (sx : Sections (s.world g) (C (s.world g)) c x)
    (sy : Sections (s.world g) (C (s.world g)) c y)
    (left : ∀ i k, real (s.world g) i → real (s.world g) k →
      ((extension M g).atPair A' (j.j i) (j.j k) ↔ (s.world g).atPair x i k))
    (right : ∀ i k, real (s.world g) i → real (s.world g) k →
      ((extension M g).atPair D' (j.j i) (j.j k) ↔ (s.world g).atPair y i k)) :
    DyadicTables T D a s.site (s.before g) W ∧
    Loom.vertical (s.world g) x ∧ Loom.vertical (s.world g) y ∧
    ∃ l : Inclusion (Ext (factor_first z)) (extension M g),
      (∀ i, l.j (ck (factor_first z) i) = j.j i) ∧ DataAt z l x ∧ DataAt z l y := by
  obtain ⟨_,_,_,law,_⟩ := m.evaluated g W
  exact ⟨law,vertical op bc sx,vertical op bc sy,
    same_banks z ft (intermediate_one sys s M g j k₀) tp gen both left right⟩

end IU13B1.Skipped
