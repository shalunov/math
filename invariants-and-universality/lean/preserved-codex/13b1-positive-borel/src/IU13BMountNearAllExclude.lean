import IU13BMountNearAllLowers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch
open IU13B1.NativeGstar.Rule5Mount
variable {E' : M.obj}
variable (strong : AllRanks e L E')
include strong
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
variable {κ t' : M.obj}
variable {𝓔 : ZFCModel.{0}} {ι : Inclusion M 𝓔}
variable {host : Ground M δ W Clock}
variable {enumE indexE leadE histE playE moveE labE : 𝓔.obj}
variable (ha : host.atoms = OfferedAt e A E') (hp : host.payload = e.payload) (hr : host.marks = a₀.marks)
    (ex : Expansion ι host enumE moveE indexE leadE) (tr : Track ι host moveE histE playE)
    (av : Policies.Available ι δ W enumE)
include ha hp hr ex tr av

omit ex tr av in
theorem AllRanks.exclude (wood : Woodin M δ) (seven : RuleSeven e)
    (choices : Choices e A) (abc : Current.Alphabet M κ Γ) (dk : M.mem δ κ)
    (delay : Current.Delay M D T Γ Tree) (av : Policies.Available ι δ W enumE) :
    ¬ ExpandedLive ι host Γ Tree enumE := by
  rintro ⟨_,_,_,histE,playE,labE,expn,track,live⟩
  obtain ⟨α,j,X,r,ad,pr,leg,vm,vl,row,minimal⟩ :=
    host.minimum expn track Γ labE a₀.ord (below_le a₀.ord a₀.anchor (at_top _ _))
      (S:=Tree) (Rank:=Tower) (Sats:=a₀.sats) (Lang:=e.lang) (by rw [ha,hp]; exact e.root)
  rw [hp] at row
  have bound : M.mem (M.succ α) (M.succ θ) := by
    obtain ⟨_,_,_,_,_,_,rfl,_,sp,_⟩ := row
    exact (pair_domain a₀.satMap sp).1
  obtain ⟨g,gm,tu,hit⟩ := e.read_entry row
  have da := first_label track abc dk delay live bound (pair_domain gm tu.1).2 a₀
  obtain ⟨ut,ar,_⟩ := previous_placed strong.slots ha expn track pr
  rw [ha] at leg
  obtain ⟨⟨wt,wa,_,hi,cap⟩,mark,repeatable⟩ := (e.selected_legal choices r ut).mp leg
  obtain ⟨η,args,σ,f,smaller,dh,_,fm,p,front,order,old⟩ :=
    e.repeat_at ad da bound pr.2.1 ut ar gm hit repeatable
  have ht : M.mem η (M.succ θ) := by
    rcases (M.mem_succ _ _).mp smaller with m|m
    · exact below_top (a₀.ord.1 _ ad _ m)
    exact m.symm ▸ below_top ad
  obtain ⟨big,top⟩ := e.seven seven wt wa (M.laws.infinity.1.2 _ pr.2.1)
    ht dh fm old
  obtain ⟨last,db,sized⟩ := big.mp hi
  have bot := Rule5.ordinal_in_actual_rank a₀.ord a₀.lev ht last
    (fm.2 _ (M.laws.infinity.1.2 _ pr.2.1)).1
  have low := sized.sound a₀.ord a₀.lev (below_top (below_le a₀.ord ht bot))
  obtain ⟨lt,eq,_,slot,lastEq⟩ := read_height delay.start pr.2.1 vm gm tu a₀.ord a₀.lev ad
    smaller fm p front order last (top.mp cap).2
  subst η
  have here := (e.current M.laws.infinity.1.1 (Calculus.empty_map M M.two)
    (Calculus.empty_map M M.omega) ht (below_top (below_top db)) fm old).mp mark
  obtain ⟨_,head⟩ := force_tree pr.2.1 vm gm tu fm p front order slot here.2
  rw [head] at low
  exact minimal _ lt (AllRanks.descent strong ha hp hr expn track av wood live pr wt wa vm vl gm tu
    ht db low fm p front order lastEq old)

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
