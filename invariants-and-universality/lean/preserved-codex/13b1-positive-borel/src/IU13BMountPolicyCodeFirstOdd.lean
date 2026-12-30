import IU13BMountPolicyCodeIssueOdd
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

variable (e : Equipped a₀ Tree Subtype High Cap)

variable {Worlds νH τ ξ ψ : M.obj}

def StartsWith (a₀ : Materials M δ W θ Tower νL Pool Par) (Tree Clock Sub νH : M.obj) :=
  ∃ H C, ∃ e : Equipped a₀ Tree Sub H C, ∃ p₀ : Start e Clock, RuleSeven e ∧
    ∃ u d l x τ w g h,
      M.mem M.two d ∧ M.atPair e.atoms.domain u d ∧ M.atPair e.atoms.arity u M.two ∧
      M.mem u e.atoms.elastic ∧ M.mem u e.atoms.root ∧
      M.app p₀.first (ready M (origin M)) = M.ordered M.one
        (M.ordered (origin M) (IITriple M l M.empty u)) ∧
      Realized M M.empty M.omega Tower a₀.sats e.lang e.payload Tree M.empty M.empty u νL ∧
      OddComparison e νH M.empty M.empty M.empty M.empty u d x τ w g h

theorem HasOpening.first (start : HasOpening a₀ Tree Clock Subtype)
    (wood : Woodin M δ) (agree : AgreesAt M Worlds Γ a₀.codes Tower a₀.sats νL νH)
    (present : M.mem Tree Worlds) (gap : M.mem (M.succ (triple M νL)) νH)
    (ht : M.mem (M.succ νH) (M.succ θ))
    (small : M.mem Tree (M.app Tower νL)) (delay : Current.Delay M D T Γ Tree) :
    StartsWith a₀ Tree Clock Subtype νH := by
  obtain ⟨H,C,e,seven,⟨p₀⟩⟩ := start
  obtain ⟨u,d,l,lo,ud,ua,el,rt,at₀,row⟩ := p₀.initial_rank
  obtain ⟨x,τ,w,g,h,cmp⟩ :=
    e.issue_odd wood seven agree present gap ht small delay.start M.laws.infinity.1.1
      (Calculus.empty_map M _) (Calculus.empty_map M _) (Calculus.empty_map M Γ)
      delay.start ((e.root _).mp rt).1 el ud ua row
  exact ⟨H,C,e,p₀,seven,u,d,l,x,τ,w,g,h,lo,ud,ua,el,rt,at₀,row,cmp⟩

def ComparedPair (M : ZFCModel.{0}) (δ κ W Clock Γ B : M.obj) :=
  ∃ Z Y D O X N, Current.Dual M δ κ Clock Γ B Z Y ∧
    Current.Delay M D X Γ Z ∧ Current.Delay M O N Γ Y ∧ Current.Advance M D ∧ Current.Stay M O ∧
    ∃ θ Tower νL νH, ∃ a : Materials M δ W θ Tower νL (M.app W δ) M.empty,
      M.mem Z (M.app Tower νL) ∧ M.mem Y (M.app Tower νL) ∧
      M.mem (M.succ (triple M νL)) νH ∧ M.mem (M.succ νH) (M.succ θ) ∧
      AgreesAt M (M.pair Z Y) Γ a.codes Tower a.sats νL νH ∧
      ∀ Sub Sub', StartsWith a Z Clock Sub νH ∨ StartsWith a Y Clock Sub' νH

theorem compared_pair [Countable M.obj] (wd : Woodin M δ) (dk : M.mem δ κ) (lev : levels M δ W)
    (src : Signed M δ κ W Clock B)
    (clk : IU13B1.NativeGstar.GStarBinaryClock M Clock) (abc : Current.Alphabet M κ Γ) :
    ComparedPair M δ κ W Clock Γ B := by
  obtain ⟨Z,Y,D,O,X,N,dual,delay,delay',adv,stay⟩ := retained src clk abc
  obtain ⟨t,r,n,m,a,mem,gap,ht,ag⟩ := twins wd.1 lev (M.pair Z Y) Γ
  have inside := a.lev.trans a.ord (below_top (below_le a.ord a.anchor (at_top _ _))) _ mem
  have zl := (M.laws.pair_spec Z Y Z).mpr (.inl rfl)
  have yr := (M.laws.pair_spec Z Y Y).mpr (.inr rfl)
  have z := inside _ zl
  have y := inside _ yr
  refine ⟨Z,Y,D,O,X,N,dual,delay,delay',adv,stay,t,r,n,m,a,z,y,gap,ht,ag,?_⟩
  intro Sub Sub'
  exact (openings a a wd dk z y delay delay' dual Sub Sub').imp
    (fun h => h.first wd ag zl gap ht z delay) (fun h => h.first wd ag yr gap ht y delay')

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
