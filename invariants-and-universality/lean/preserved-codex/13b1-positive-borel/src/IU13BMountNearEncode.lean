import IU13BMountNearLiteral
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

theorem write (cert : FixedRow a₀ (M.succ β) α d (M.succ (M.succ k)) h B)
    (ht : M.mem (M.succ (M.succ β)) (M.succ θ)) (db : M.mem δ β)
    (ad : M.mem α δ) (ina : Inaccessible M α) (da : M.mem d α)
    (kw : M.mem k M.omega) (ind : Indexed M k h) (last : M.app h (M.succ k) = β)
    (keep : Includes M p (M.succ (M.succ k)) a h) :
    CoversFront M (M.app Tower (M.succ (M.succ β))) δ
      (M.ordered (key a₀ k) (Rule5.token M d (M.succ k) B)) p a query := by
  obtain ⟨b,S,C,bl,su,cu,bu,val,pk,row⟩ := cert
  let q := M.succ (M.succ k)
  have sw := M.laws.infinity.1.2 _ kw
  have qw := M.laws.infinity.1.2 _ sw
  obtain ⟨A,hit⟩ := M.cut (M.app Tower (M.succ β)) (push q (M.env h))
    (fun v => ∃ i, M.mem i (v 1) ∧ M.atPair (v 2) i (v 0)) (by sets16410)
  change ∀ z, M.mem z A ↔ M.mem z (M.app Tower (M.succ β)) ∧ ∃ i, M.mem i q ∧ M.atPair h i z at hit
  have top := fun X (sub : M.sub X (M.app Tower (M.succ β))) =>
    (a₀.lev.2 _ ht X).mpr ⟨_,at_top _ _,sub⟩
  have bt := below_top (below_le a₀.ord ht (at_top _ _))
  have tr := a₀.lev.trans a₀.ord bt
  have sm x (xd : M.mem x δ) := Face.level_subset a₀ ht (below_top (below_top db)) _
    ((a₀.stages.2 _ (at_top _ _) _).mpr ⟨x,xd,show M.sub (M.app W x) (M.app W x) from fun _ h => h⟩)
  refine ⟨A,top _ (fun x h => ((hit x).mp h).1),?_,query_iff.mpr ?_⟩
  · intro i ip
    obtain ⟨j,jq,eq⟩ := keep i ip
    rw [←eq]
    have m := pk.1.2 _ (M.omega_ord.1 _ qw _ jq)
    exact (hit _).mpr ⟨m.1,j,jq,m.2⟩
  refine ⟨d,_,rfl,q,B,rfl,_,sw,α,ad,_,sm _ ad,_,sm _ (a₀.inc.1.1.1 _ ad _ da),rfl,rfl,
    (small_iff a₀ ht (below_top (below_top db))).mpr ⟨ad,ina,da,rfl,rfl⟩,
    _,top _ (fun _ h => h),_,a₀.lev.ordinals a₀.ord ht _ (at_top _ _),b,bl,S,su,C,cu,
    actual_lower_universe a₀.ord a₀.lev ht,val,?_,?_,?_,row⟩
  · apply (contains_iff tr pk qw).mpr
    intro z za
    obtain ⟨_,i,iq,hx⟩ := (hit z).mp za
    exact ⟨i,iq,map_at pk.1 hx⟩
  · exact (listed_iff tr (Face.nat_subset a₀ bt (below_top db)) pk kw).mpr ind
  exact ⟨_,a₀.lev.ordinals a₀.ord bt _ (at_top _ _),rfl,last ▸ pk.2 _ sw⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
