import IU13BMountWitnessSelected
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
def AnsweringGames (M : ZFCModel.{0}) (δ κ W Clock Γ B : M.obj) :=
  ∃ Z Y D O X N, Current.Dual M δ κ Clock Γ B Z Y ∧
    Current.Delay M D X Γ Z ∧ Current.Delay M O N Γ Y ∧ Current.Advance M D ∧ Current.Stay M O ∧
    ∃ θ Tower νL νH, ∃ a : Materials M δ W θ Tower νL (M.app W δ) M.empty,
      Witness.Stable a ∧ M.Cofinality θ θ ∧ M.mem δ θ ∧
      M.mem Z (M.app Tower νL) ∧ M.mem Y (M.app Tower νL) ∧
      M.mem (Rule5.nativeRankFour M (M.succ (triple M νL))) νH ∧ M.mem (M.succ νH) (M.succ θ) ∧
      AgreesAt M (M.pair Z Y) Γ a.codes Tower a.sats νL νH ∧
      (Witness.Selected a Z Clock Γ νH ∨ Witness.Selected a Y Clock Γ νH)

theorem answering_games [Countable M.obj] (wd : Woodin M δ) (dk : M.mem δ κ) (lev : levels M δ W)
    (src : Arena.Signed M δ κ W Clock B)
    (clk : IU13B1.NativeGstar.GStarBinaryClock M Clock) (abc : Current.Alphabet M κ Γ) :
    AnsweringGames M δ κ W Clock Γ B := by
  obtain ⟨Z,Y,D,O,X,N,dual,delay,delay',adv,stay⟩ := retained src clk abc
  obtain ⟨t,r,n,m,a,sta,cf,dt,mem,room,ht,ag⟩ := Witness.select_wide wd.1 lev (M.pair Z Y) Γ
  have inside := a.lev.trans a.ord (below_top (below_le a.ord a.anchor (at_top _ _))) _ mem
  have zl := (M.laws.pair_spec Z Y Z).mpr (.inl rfl)
  have yr := (M.laws.pair_spec Z Y Y).mpr (.inr rfl)
  have z := inside _ zl
  have y := inside _ yr
  refine ⟨Z,Y,D,O,X,N,dual,delay,delay',adv,stay,t,r,n,m,a,sta,cf,dt,z,y,room,ht,ag,?_⟩
  have gap := (Witness.room (ord_mem a.ord (below_le a.ord ht (at_top _ _))) room).2.1
  obtain ⟨e⟩ := a.equip Z M.empty M.empty M.empty
  obtain ⟨f⟩ := a.equip Y M.empty M.empty M.empty
  obtain ⟨Sub,link⟩ := Witness.attachment e
  obtain ⟨Sub',link'⟩ := Witness.attachment f
  obtain ⟨h,c,s⟩ := e.bind_seven Sub
  obtain ⟨h',c',s'⟩ := f.bind_seven Sub'
  obtain ⟨_,gate⟩ := (e.bind Sub h c).gate gap ht
  obtain ⟨_,gen,_⟩ := IU11121.Forcing.generate (levyOrder M δ) (levy_empty M δ)
  rcases gate.select (f.bind Sub' h' c') wd dk s s' z y delay delay' dual gen with ⟨⟨p⟩⟩|⟨⟨p⟩⟩
  · exact .inl (Witness.selected p (link _ _) s
      (Witness.answers p sta cf dt room (link _ _) wd s ag zl z delay.start))
  exact .inr (Witness.selected p (link' _ _) s'
    (Witness.answers p sta cf dt room (link' _ _) wd s' ag yr y delay'.start))

open IU13B1.Skipped IU13B.ModelBT IU13B2.Dyadic.InternalTree.Rise
/-- The payoffs and the codec are the literal objects supplied by the
Wadge reduction. Both signs use the matched rank construction for the first comparison and the cofinal family of issuers. -/
theorem original_answering_games [Countable M.obj] (wd : Woodin M δ) (below : M.mem M.omegaTwo δ)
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
      AnsweringGames M δ κ V Clock Γ R ∧ AnsweringGames M δ κ V Clock Γ S := by
  obtain ⟨d₀,a,b,P₀,T₀,pad,pack,f,g,h,R,S,V,Clock,codec,red,blue,lev,clk,left,right⟩ :=
    original_two_programs wd below dk mk pair num dm di rl rr first second pos neg
  obtain ⟨Γ,abc⟩ := Current.alphabet M κ
  exact ⟨d₀,a,b,P₀,T₀,pad,pack,f,g,h,R,S,V,Clock,Γ,codec,red,blue,lev,clk,abc,
    answering_games wd dk lev left clk abc,answering_games wd dk lev right clk abc⟩




end NodeCode
end Policies
end Arena
end IU13B1.Neeman
