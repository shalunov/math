import IU13BMountSlotOffer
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


variable {J₀ J₁ I₀ I₁ Q₀ F₀ A₀ f₀ S₀ B₀ g₀ A₁ f₁ S₁ B₁ g₁ : M.obj}


open IU13B1.NativeGstar.Rule5Mount
variable {B₀₀ : Rule5Mount.Book M} {I Z₀ O append raw₀ typed : M.obj}
variable {E' : M.obj}

variable (gate : Gate e νH E) (st : Stock e E E')
include gate st

theorem stock_roots (A : M.obj) (wood : Woodin M δ)
    (low : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree) :
    Roots M (OfferedAt e A E') δ := by
  intro z zd
  obtain ⟨d,u,zd,dd,ut,dm,ar,el,rt,nd⟩ := gate.starts A wood low empty _ zd
  refine ⟨d,u,zd,dd,ut,dm,ar,(st _).mpr ⟨el,ut,?_⟩,rt,nd⟩
  obtain ⟨_,_,_,_,_,g,rfl,rk,sat,lang,pay,_,gm,_,endAt,hit⟩ := ((e.root _).mp rt).2
  obtain ⟨_,lev⟩ := a₀.lev.1
  refine ⟨M.empty,νL,g,M.laws.infinity.1.1,ar,a₀.anchor,a₀.high,?_,
    fun _ h => (M.laws.empty_spec _ h).elim,map_at gm endAt,?_⟩
  · rw [map_at lev rk]; exact gm
  rw [map_at e.lm lang,map_at e.pm pay,map_at a₀.satMap sat]
  exact hit

theorem stock_issue (wood : Woodin M δ) (bt : M.mem (M.succ β) (M.succ θ))
    (db : M.mem δ β) (kw : M.mem k M.omega)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (vm : M.Map V k Γ) (tu : NativeRule6Tuple M Tree V k β g)
    (kept : ∀ i, M.mem i (M.succ k) → M.mem (M.app g i) (M.app Tower β)) (zd : M.mem z δ) :
    ∃ d u, M.mem z d ∧ M.mem d δ ∧ M.mem u e.atoms.types ∧ M.atPair e.atoms.domain u d ∧
      M.atPair e.atoms.arity u (M.succ (M.succ k)) ∧ M.mem u E' ∧
      Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ β)) g (M.app e.payload u) := by
  obtain ⟨d,u,lt,dd,ut,ud,ua,el,hit⟩ := gate.issue wood bt db (M.laws.infinity.1.2 _ kw) gm kept zd
  exact ⟨d,u,lt,dd,ut,ud,ua,(st _).mpr ⟨el,ut,placed_of_tuple kw ua bt db gm vm tu hit⟩,hit⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
