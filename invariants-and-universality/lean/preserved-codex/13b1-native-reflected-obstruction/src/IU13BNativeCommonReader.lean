import IU13BExtendInitial
import RelayShortenResidual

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
theorem joint_at_one [Countable V.obj] (sys : System V P L T D φ ψ)
    (s : Cross.Stage V P L T D Q R V.empty)
    (d : Grid V π) (c : Loom.Circuit V A T₁ R₁ f)
    (m : V.mem i A) (b : Loom.compiled V A T₁ K π i g)
    (h : Loom.jointReader sys X S g Q R) : AtOne sys X := by
  obtain ⟨a,J,ha,nz,_,k,τ,_,_,_,_,_,_,I,z,_,v,_⟩ := h
  exact graph_at_one sys s ha nz k (Cross.graph (cut_order sys.iter.orderOn k)) z d c m b v

theorem original_reader [Countable V.obj] (sys : System V P L T D φ ψ) (hc : CH V)
    (s : Cross.Stage V P L T D Q R a)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) G)
    (j : Inclusion (s.world g) (extension M g))
    (k₀ : ∀ x, j.j ((checkInclusion s.site (s.before g)).j x) = (checkInclusion M g).j x)
    {W : Stock (s.world g)} (z : Generic (tripleOrder W) (s.active g W))
    (law : DyadicTables T D a s.site (s.before g) W)
    (l : Inclusion (Ext (factor_first z)) (extension M g))
    (e₀ : ∀ i, l.j (ck (factor_first z) i) = j.j i)
    {B : (s.world g).obj} (v : Loom.vertical (s.world g) B) (data : DataAt z l B) :
    let E := s.world g
    ∀ {P' L' S K' : E.obj} {φ' ψ' : Formula}, ∀ sys' : System E P' L' S K' φ' ψ',
      ∀ {Q' R' : E.obj}, ∀ s' : Cross.Stage E P' L' S K' Q' R' E.empty,
        ∀ {N' Y' U' S' : E.obj}, Mounted s' N' Y' U' S' →
          AtOne sys' B ∧ ∃ D f, Loom.jointReader sys' B D f Q' R' := by
  intro E P' L' S K' φ' ψ' sys' Q' R' s' N' Y' U' S' m'
  have : Countable E.obj := extension_countable s.site (s.before g)
  obtain ⟨π,A,L₀,R₀,f,K,i,u,D,t,d,c,m,w,b,r,n,y,bank,both⟩ := data
  have h := Loom.signed_residual s M g j k₀ z l e₀ b bank both
  have q := Loom.shorten_residual sys hc s M g j z law l h v c m d r w b sys' s' m'
  exact ⟨joint_at_one sys' s' d c m r q,_,_,q⟩

theorem first_system [Countable V.obj] (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) G)
    {A' B' D' t' : (extension M g).obj}
    (tp : ∀ U, (extension M g).mem U t' ↔ CantorOpen (extension M g) U)
    (gen : Generated (extension M g) (C (extension M g)) t' B')
    (both : JointTrace (extension M g) B' A' D')
    (fs : Findings sys M g A' D') :
    ∃ a Q R, ∃ s : Cross.Stage V P L T D Q R a,
      let E := s.world g
      ∃ X Y, Loom.vertical E X ∧ Loom.vertical E Y ∧
        ¬(SigmaTwo E X ∧ SigmaTwo E Y) ∧
        ∀ {P' L' S K' : E.obj} {φ' ψ' : Formula}, ∀ sys' : System E P' L' S K' φ' ψ',
          ∀ {Q' R' : E.obj}, ∀ s' : Cross.Stage E P' L' S K' Q' R' E.empty,
            ∀ {N' Y' U' S' : E.obj}, Mounted s' N' Y' U' S' →
              AtOne sys' X ∧ AtOne sys' Y ∧
              (∃ D f, Loom.jointReader sys' X D f Q' R') ∧
               ∃ D f, Loom.jointReader sys' Y D f Q' R' := by
  obtain ⟨a,Q,R,s,j,k,W,z,law,l,e,X,Y,h,c,b,d,bad⟩ := actual_tables sys M g tp gen both fs
  refine ⟨a,Q,R,s,X,Y,h,c,bad,?_⟩
  intro _ _ _ _ _ _ sys' _ _ s' _ _ _ _ m'
  have t := original_reader sys hc s M g j k z law l e h b sys' s' m'
  have u := original_reader sys hc s M g j k z law l e c d sys' s' m'
  exact ⟨t.1,u.1,t.2,u.2⟩

/-- Preserve the original section and complement witnesses alongside the two shortened readings. -/
theorem protected_first_system [Countable V.obj] (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) G)
    {A' B' D' t' : (extension M g).obj}
    (tp : ∀ U, (extension M g).mem U t' ↔ CantorOpen (extension M g) U)
    (gen : Generated (extension M g) (C (extension M g)) t' B')
    (both : JointTrace (extension M g) B' A' D')
    (fs : Findings sys M g A' D') :
    ∃ a Q R, ∃ s : Cross.Stage V P L T D Q R a,
      let E := s.world g
      ∃ X Y t B P₁,
        (∀ U, E.mem U t ↔ CantorOpen E U) ∧ Generated E (C E) t B ∧
        E.Product (C E) (C E) P₁ ∧ complement E P₁ X Y ∧
        Sections E (C E) B X ∧ Sections E (C E) B Y ∧
        Loom.vertical E X ∧ Loom.vertical E Y ∧
        ¬(SigmaTwo E X ∧ SigmaTwo E Y) ∧
        ∀ {P' L' S K' : E.obj} {φ' ψ' : Formula}, ∀ sys' : System E P' L' S K' φ' ψ',
          ∀ {Q' R' : E.obj}, ∀ s' : Cross.Stage E P' L' S K' Q' R' E.empty,
            ∀ {N' Y' U' S' : E.obj}, Mounted s' N' Y' U' S' →
              AtOne sys' X ∧ AtOne sys' Y ∧
              (∃ D f, Loom.jointReader sys' X D f Q' R') ∧
               ∃ D f, Loom.jointReader sys' Y D f Q' R' := by
  obtain ⟨a,Q,R,_,_,s,_,_,_,_,mount,j,k,W,z,_,_,ft,t,B,P₁,X,Y,top,cantor,prod,_,comp,sx,sy,x,y,_,_,bad,_⟩ := fs
  obtain ⟨law,h,c,l,e,b,d⟩ := at_world sys s M g j k z mount ft tp gen both top cantor sx sy x y
  refine ⟨a,Q,R,s,X,Y,t,B,P₁,top,cantor,prod,comp,sx,sy,h,c,bad,?_⟩
  intro _ _ _ _ _ _ sys' _ _ s' _ _ _ _ m'
  have t := original_reader sys hc s M g j k z law l e h b sys' s' m'
  have u := original_reader sys hc s M g j k z law l e c d sys' s' m'
  exact ⟨t.1,u.1,t.2,u.2⟩

end IU13B1.CrossCut
