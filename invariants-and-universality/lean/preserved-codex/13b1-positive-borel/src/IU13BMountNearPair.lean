import IU13BMountNearSelect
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
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
variable {κ Tree' Subtype' High' Cap' D' T' : M.obj}

def Selected (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty) (Tree Clock Γ νH : M.obj) :=
  ∃ Sub H C, ∃ e : Equipped a₁ Tree Sub H C, ExactNames e ∧ ∃ p : Policy e Clock νH, ∃ I₀, OrderedPolicy p I₀ Γ ∧ Shifts p I₀ Γ

theorem Selected.supply
    (sel : HasPreferred e₁ Clock νH) (names : ExactNames e₁) (delay : Current.Delay M D S Γ Tree)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (link : Attached e₁) (wood : Woodin M δ) (seven : RuleSeven e₁)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree) :
    Selected a₁ Tree Clock Γ νH := by
  obtain ⟨p,I₀,L,supported,read⟩ := sel
  have all := answers p stable cf dt gap link wood seven agree present tree empty
  have pol : OrderedPolicy p I₀ Γ := ⟨link,seven,plays cf dt all,L,supported,read⟩
  exact ⟨_,_,_,e₁,names,p,I₀,pol,selected pol stable names cf wood dt delay⟩

theorem named_pair [Countable M.obj] (wd : Woodin M δ) (dk : M.mem δ κ)
    (sta : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (room₀ : M.mem (nativeRankFour M (M.succ (triple M νL))) νH) (ht : M.mem (M.succ νH) (M.succ θ))
    (z : M.mem Tree (M.app Tower νL)) (y : M.mem Tree' (M.app Tower νL))
    (delay : Current.Delay M D T Γ Tree) (delay' : Current.Delay M D' T' Γ Tree')
    (dual : Current.Dual M δ κ Clock Γ B Tree Tree')
    (ag : AgreesAt M (M.pair Tree Tree') Γ a₁.codes Tower a₁.sats νL νH) :
    Selected a₁ Tree Clock Γ νH ∨ Selected a₁ Tree' Clock Γ νH := by
  have gap := (room (ord_mem a₁.ord (below_le a₁.ord ht (at_top _ _))) room₀).2.1
  obtain ⟨e,ne⟩ := named a₁ Tree M.empty M.empty M.empty
  obtain ⟨f,nf⟩ := named a₁ Tree' M.empty M.empty M.empty
  obtain ⟨Sub,link⟩ := attachment e
  obtain ⟨Sub',link'⟩ := attachment f
  obtain ⟨h,c,sv⟩ := e.bind_seven Sub
  obtain ⟨h',c',sv'⟩ := f.bind_seven Sub'
  obtain ⟨_,gate⟩ := (e.bind Sub h c).gate gap ht
  obtain ⟨_,gen,_⟩ := IU11121.Forcing.generate (levyOrder M δ) (levy_empty M δ)
  apply (prefer_sign gate (f.bind Sub' h' c') wd dk sv sv' z y delay delay' dual gen).imp
  · exact fun p => Selected.supply p ne delay sta cf dt room₀ (link _ _) wd sv ag
      ((M.laws.pair_spec _ _ _).mpr (.inl rfl)) z delay.start
  exact fun p => Selected.supply p nf delay' sta cf dt room₀ (link' _ _) wd sv' ag
    ((M.laws.pair_spec _ _ _).mpr (.inr rfl)) y delay'.start


end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
