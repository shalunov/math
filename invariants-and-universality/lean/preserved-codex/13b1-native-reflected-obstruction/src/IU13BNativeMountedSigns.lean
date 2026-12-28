import IU13BNativeCommonReader
import RelayIndexSigns
import IU13BSparseScrutiny

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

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
/-- Read the positive and negative tests from the same mounted panel and index. -/
theorem fixed_signed_views (h : Loom.mountedSigns V X) :
    ∃ π z a b c d, ∃ e : Loom.Plate V, ∃ n,
      Grid V π ∧ V.mem z (C V) ∧
      ∀ x y, V.mem x (C V) → V.mem y (C V) →
        (V.atPair X x y ↔ Loom.mountedSign V π z a b c d e n (Loom.registered V π z) x y True) ∧
        (¬ V.atPair X x y ↔ Loom.mountedSign V π z a b c d e n (Loom.registered V π z) x y False) := by
  obtain ⟨π,z,a,b,c,d,e,n,gr,hz,_,_,_,_,_,_,_,_,_,_,spec⟩ := h
  refine ⟨π,z,a,b,c,d,e,n,gr,hz,?_⟩
  intro x y hx hy
  exact ⟨by simpa only [iff_true] using spec x y hx hy True,
    by simpa only [iff_false] using spec x y hx hy False⟩

theorem mounted [Countable V.obj] (sys : System V P L T D φ ψ)
    (s : Cross.Stage V P L T D Q R V.empty)
    (m : Mounted s N Y U H) (v : Loom.vertical V X) (h : ∃ S g, Loom.jointReader sys X S g Q R) :
    Loom.mountedSigns V X := by
  obtain ⟨_,_,a,J,ha,nz,_,k,_,_,_,_,t,w,d,_⟩ := h
  let B := Cross.graph (cut_order sys.iter.orderOn k)
  exact Loom.trace_signs sys k ha nz s m B t w v (Loom.ground_reader B w d)

theorem signed_pair [Countable V.obj] (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) G)
    {A' B' D' t' : (extension M g).obj}
    (tp : ∀ U, (extension M g).mem U t' ↔ CantorOpen (extension M g) U)
    (gen : Generated (extension M g) (C (extension M g)) t' B')
    (both : JointTrace (extension M g) B' A' D')
    (fs : Findings sys M g A' D') :
    ∃ a Q R, ∃ s : Cross.Stage V P L T D Q R a,
      let E := s.world g
      ∃ X Y, Loom.mountedSigns E X ∧ Loom.mountedSigns E Y ∧ ¬(SigmaTwo E X ∧ SigmaTwo E Y) := by
  obtain ⟨a,Q,R,s,X,Y,u,v,n,choose⟩ := first_system sys hc M g tp gen both fs
  have : Countable (s.world g).obj := extension_countable s.site (s.before g)
  obtain ⟨_,_,_,_,_,_,σ⟩ := Construction.system (s.world g)
  obtain ⟨_,_,s',_,_,_,_,m'⟩ := at_empty σ
  obtain ⟨_,_,h,t⟩ := choose σ s' m'
  exact ⟨a,Q,R,s,X,Y,mounted σ s' m' u h,mounted σ s' m' v t,n⟩

/-- The two mounted readings and the original countable-stage scrutiny are for one common stage. -/
theorem shared_stage_obstructions [Countable V.obj] (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) G)
    {A' B' D' t' : (extension M g).obj}
    (tp : ∀ U, (extension M g).mem U t' ↔ CantorOpen (extension M g) U)
    (gen : Generated (extension M g) (C (extension M g)) t' B')
    (both : JointTrace (extension M g) B' A' D')
    (fs : Findings sys M g A' D') :
    ∃ a Q R, ∃ s : Cross.Stage V P L T D Q R a,
      let E := s.world g
      ∃ X Y, Loom.mountedSigns E X ∧ Loom.mountedSigns E Y ∧
        ¬(SigmaTwo E X ∧ SigmaTwo E Y) ∧
        ∃ P' L' S K' φ' ψ', ∃ sys' : System E P' L' S K' φ' ψ',
          AtOne sys' X ∧ AtOne sys' Y ∧ Scrutiny sys' X := by
  obtain ⟨a,Q,R,s,X,Y,t,B,P₁,top,cantor,prod,comp,sx,sy,u,v,n,choose⟩ :=
    protected_first_system sys hc M g tp gen both fs
  have : Countable (s.world g).obj := extension_countable s.site (s.before g)
  obtain ⟨_,_,_,_,_,_,σ⟩ := Construction.system (s.world g)
  obtain ⟨_,_,s',_,_,_,_,m'⟩ := at_empty σ
  obtain ⟨x,y,h,k⟩ := choose σ s' m'
  exact ⟨a,Q,R,s,X,Y,mounted σ s' m' u h,mounted σ s' m' v k,n,
    _,_,_,_,_,_,σ,x,y,scrutiny (clash_at σ top cantor prod sx comp n x)⟩

end IU13B1.CrossCut
