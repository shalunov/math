import IU13BMountWitnessActivate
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

variable {νH X v Γ ρ : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) Par}
variable {e₁ : Equipped a₁ Tree Subtype High Cap}

theorem prior_agreement (cmp : OddComparison e νH k X s t u d x τ w g h)
    (kw : M.mem k M.omega) (vm : M.Map X k Γ)
    (pad : NativePaddedDcpPrefix M (M.app Tower νH) M.omega M.empty (M.succ k) g a) :
    ∀ i, M.mem i (M.succ k) → M.app h i = M.app a i := by
  intro i hi
  obtain ⟨v,gv,av⟩ := pad.2.1 i hi
  rw [map_at pad.1 av,←map_at cmp.upperMap gv]
  rcases M.pred _ (M.omega_ord.1 _ (M.laws.infinity.1.2 _ kw) _ hi) with rfl|⟨j,_,rfl⟩
  · exact (map_at cmp.lowerMap cmp.lowerTuple.1).trans (map_at cmp.upperMap cmp.upperTuple.1).symm
  have jk := below_le (ord_mem M.omega_ord kw) hi (at_top _ _)
  have val := (vm.2 _ jk).2
  exact (map_at cmp.lowerMap (cmp.lowerTuple.2.1 _ _ jk val)).trans
    (map_at cmp.upperMap (cmp.upperTuple.2.1 _ _ jk val)).symm

theorem chosen (cmp : OddComparison e νH k X s t u d x τ w g h)
    (kw : M.mem k M.omega) (vm : M.Map X k Γ)
    (bt : M.mem (M.succ νH) (M.succ θ))
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (ad : M.mem α δ) (ina : Inaccessible M α) (ta : M.mem τ α)
    (pad : NativePaddedDcpPrefix M (M.app Tower νH) M.omega M.empty (M.succ k) g a) :
    RecordAt a₀ k w νH a := by
  have ht := below_top (below_le a₀.ord bt (at_top _ _))
  have de := below_top (below_top (below_top a₀.high))
  have eb := (room (ordinal_le a₀.ord ht) gap).1
  have et := below_le a₀.ord ht eb
  have b := below_top et
  have hu := rank_succ_le a₀.ord et
  have nw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ kw)
  have ze := a₀.lev.ordinals a₀.ord b M.empty
    ((ord_mem a₀.ord et).1 _ de _ (a₀.inc.1.1.1 _ a₀.inc.2.1 _ M.laws.infinity.1.1))
  obtain ⟨A,am,ag,_⟩ := e.row cmp.ready cmp.arity b cmp.lowerMap cmp.lowerTruth
  obtain ⟨σ,pr,ident⟩ := full_identity M (M.succ (M.succ k))
  obtain ⟨f,pp,same⟩ := native_actual_padded_dcp_prefix (M.omega_ord.1 _ nw) cmp.lowerMap ze
  have lang : LanguageRow a₀ (M.succ (M.succ k)) τ (M.app e.lang w) :=
    e.langs w _ _ cmp.ready cmp.dom cmp.arity
  have truth := (lang.invariant hu de cmp.small cmp.lowerMap pp.1 same).mp cmp.lowerTruth
  refine ⟨_,α,τ,_,A,σ,f,gap,eb,de,ad,ina,ta,cmp.issued,am,pr,?_,?_,
    lang.certify hu de ad ina ta nw pp truth⟩
  · exact fun i iq => (ag _ (below_top iq)).trans (prior_agreement cmp kw vm pad i iq)
  intro i hi
  rw [ident _ hi,ag _ hi,same _ hi]

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
