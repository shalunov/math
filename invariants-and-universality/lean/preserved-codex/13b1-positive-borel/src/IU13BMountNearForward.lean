import IU13BMountNearDecode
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

theorem forward
    (cr : Crossing e w u p (M.succ (M.succ k)) (triple M β) (M.succ β) args σ f h)
    (ut : M.mem u e.atoms.types) (ud : M.atPair e.atoms.domain u d)
    (ua : M.atPair e.atoms.arity u (M.succ (M.succ k)))
    (db : M.mem δ β) (kw : M.mem k M.omega)
    (ind : Indexed M k h) (last : M.app h (M.succ k) = β)
    (ad : M.mem α δ) (ina : Inaccessible M α) (da : M.mem d α)
    (pad : NativePaddedDcpPrefix M (M.app Tower (M.succ (M.succ β))) M.omega M.empty p f a) :
    CoversFront M (M.app Tower (M.succ (M.succ β))) δ
      (M.ordered (key a₀ k) (Rule5.token M d (M.succ k) (M.app e.payload u))) p a query := by
  have ht := below_top (below_le a₀.ord cr.oldLevel (at_top _ _))
  have sw := M.laws.infinity.1.2 _ kw
  have qw := M.laws.infinity.1.2 _ sw
  have ze := Face.nat_subset a₀ cr.nextLevel (below_top db) _ M.laws.infinity.1.1
  obtain ⟨b,pp,same⟩ := native_actual_padded_dcp_prefix (M.omega_ord.1 _ qw) cr.hm ze
  have lang : LanguageRow a₀ (M.succ (M.succ k)) d (M.app e.lang u) := e.langs _ _ _ ut ud ua
  have truth := (lang.invariant ht (below_top db) (pair_domain e.dm ud).2 cr.hm pp.1 same).mp cr.nextTruth
  have cert := lang.certify ht (below_top db) ad ina da qw pp truth
  apply write cert ht db ad ina da kw
  · intro i ik
    obtain ⟨z,eq⟩ := ind _ ik
    exact ⟨z,(same _ (below_top (Frame.succ_lt kw ik))).trans eq⟩
  · exact (same _ (at_top _ _)).trans last
  intro i ip
  obtain ⟨j,jq,ji⟩ := cr.pr.2.2 _ (cr.size _ ip)
  obtain ⟨v,fv,av⟩ := pad.2.1 _ ip
  exact ⟨j,jq,by rw [same _ jq,cr.order _ jq,ji,cr.front _ ip,map_at cr.fm fv,map_at pad.1 av]⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
