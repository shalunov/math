import IU13BMountPolicyCodePosition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable {e : Equipped a₀ Tree Subtype High Cap}

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

variable {Signed Lq v : M.obj}

variable {i₀ α₀ K₀ R' Y' j₀ E' F' H' l₀ r' : M.obj}

variable {ρ i' a'₀ r₀ f₀ t₀ T' G' Y₀ U' j' : M.obj}

variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) Par}
variable {e₁ : Equipped a₁ Tree Subtype High Cap}
variable (reg : Regional M δ W (M.app Tower θ) P d ρ f)

variable {μ f' z₀ P' : M.obj}

variable {r₁ : GStarRound M}

def PositionedOpening (a₁ : Materials M δ W θ Tower νL (M.app W δ) Par) (Tree Clock Sub νH : M.obj) :=
  ∃ H C, ∃ e : Equipped a₁ Tree Sub H C, ∃ p₀ : Policy e Clock νH, RuleSeven e ∧
    ∃ r : GStarRound M, Turn p₀ (origin M) r ∧ r.n = M.empty ∧ r.k = M.empty ∧
      r.s = M.empty ∧ r.t = M.empty ∧ M.mem r.u e.atoms.root ∧
      Realized M M.empty M.omega Tower a₁.sats e.lang e.payload Tree r.k M.empty r.u νL ∧
      ∃ d x g h, M.mem M.two d ∧ M.atPair e.atoms.domain r.u d ∧
        MovesAt a₁ νH d (M.succ r.k) g ∧
        ∀ z, M.mem z δ → ∃ τ w, M.mem z τ ∧ ReadyReply e νH r.k M.empty r.s r.t r.u d x τ w g h ∧
          Position e r νH d x τ w g ∧
          Sliced a₁ (M.succ (M.succ νL)) h (M.succ (M.succ r.k)) τ (M.app e.payload w)

theorem SpanningOpening.positioned (op : SpanningOpening a₁ Tree Clock Subtype νH)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) : PositionedOpening a₁ Tree Clock Subtype νH := by
  obtain ⟨H,C,e,p,s,r,turn,rn,rk,rs,rt,root,row,d,x,g,h,td,ud,moves,all⟩ := op
  refine ⟨H,C,e,p,s,r,turn,rn,rk,rs,rt,root,row,d,x,g,h,td,ud,moves,?_⟩
  intro z zd
  obtain ⟨τ,w,zt,reply,span,issued⟩ := all z zd
  exact ⟨τ,w,zt,reply,span.position cf dt p.guard.bound p.guard.above reply.1 turn.legal.2.1 s,issued⟩

def PositionedGames (M : ZFCModel.{0}) (δ κ W Clock Γ B : M.obj) :=
  ∃ Z Y D O X N, Current.Dual M δ κ Clock Γ B Z Y ∧
    Current.Delay M D X Γ Z ∧ Current.Delay M O N Γ Y ∧ Current.Advance M D ∧ Current.Stay M O ∧
    ∃ θ Tower νL νH, ∃ a : Materials M δ W θ Tower νL (M.app W δ) M.empty,
      M.Cofinality θ θ ∧ M.mem δ θ ∧
      M.mem Z (M.app Tower νL) ∧ M.mem Y (M.app Tower νL) ∧
      M.mem (M.succ (triple M νL)) νH ∧ M.mem (M.succ νH) (M.succ θ) ∧
      AgreesAt M (M.pair Z Y) Γ a.codes Tower a.sats νL νH ∧
      ∀ Sub Sub', PositionedOpening a Z Clock Sub νH ∨ PositionedOpening a Y Clock Sub' νH


theorem SpanningGames.positioned (h : SpanningGames M δ κ W Clock Γ B) : PositionedGames M δ κ W Clock Γ B := by
  obtain ⟨Z,Y,D,O,X,N,dual,delay,delay',adv,stay,t,r,n,m,a,cf,dt,z,y,gap,ht,ag,both⟩ := h
  exact ⟨Z,Y,D,O,X,N,dual,delay,delay',adv,stay,t,r,n,m,a,cf,dt,z,y,gap,ht,ag,fun A B =>
    (both A B).imp (fun b => b.positioned cf dt) (fun b => b.positioned cf dt)⟩

open IU13B1.Skipped IU13B.ModelBT IU13B2.Dyadic.InternalTree.Rise
theorem original_positioned_games [Countable M.obj] (wd : Woodin M δ) (below : M.mem M.omegaTwo δ)
    (dk : M.mem δ κ) (mk : Large.Measurable M κ)
    (pair : M.Product (M.power M.omega) (M.power M.omega) P)
    (num : Numbering M k) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (rl : real M l) (rr : real M r)
    (first : Outcomes M F d k l r Q) (second : Outcomes M F d k r l H)
    (pos : coded_payoff M P I A Q) (neg : coded_payoff M P I D H) :
    ∃ d₀ a b P₀ T₀ pad pack f g h R S V Clock Γ,
      MicroRealCodec M d₀ a b P₀ T₀ pad pack f g h ∧
      M.Rel (M.power M.omega) (M.power M.omega) R (BinaryWadgeLead M d₀ f g h I A) ∧
      M.Rel (M.power M.omega) (M.power M.omega) S (BinaryWadgeLead M d₀ f g h I D) ∧
      levels M δ V ∧ IU13B1.NativeGstar.GStarBinaryClock M Clock ∧ Current.Alphabet M κ Γ ∧
      PositionedGames M δ κ V Clock Γ R ∧ PositionedGames M δ κ V Clock Γ S := by
  obtain ⟨d₀,a,b,P₀,T₀,pad,pack,f,g,h,R,S,V,Clock,Γ,codec,red,blue,lev,clk,abc,left,right⟩ :=
    original_spanning_games wd below dk mk pair num dm di rl rr first second pos neg
  exact ⟨d₀,a,b,P₀,T₀,pad,pack,f,g,h,R,S,V,Clock,Γ,codec,red,blue,lev,clk,abc,
    left.positioned,right.positioned⟩



end NodeCode
end Policies
end Arena
end IU13B1.Neeman
