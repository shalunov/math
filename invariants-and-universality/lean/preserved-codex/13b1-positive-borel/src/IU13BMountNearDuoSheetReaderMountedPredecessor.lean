import IU13BMountNearDuoSheetReaderMounted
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

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {root : M.obj}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)
variable (cur : Recorded p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ X f h₀ r₁ i models labels)

def MountedOdd (_e₁ : Equipped a₁ Tree Subtype High Cap)
    (X models labels i P F U b : M.obj) (r : Loom.GStarRound M) :=
  (r.k = M.empty ∧ P = X ∧ F = b ∧ U = M.empty) ∨
    (r.k ≠ M.empty ∧ M.mem r.l r.n ∧ ∃ A H τ ρ β C B Y j l t L g,
      A = M.app models r.l ∧ H = M.app labels r.l ∧ M.mem τ i ∧ M.mem i ρ ∧
      Mounted M δ A X τ ρ β C B Y j l t L P g ∧ U = M.app g H)

include o cur in
theorem Recorded.mounted_odd :
    ∃ P F U β C B,
      FoundWord p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i models labels P F U β C B ∧
      MountedOdd e₁ X models labels i P F U f r₁ := by
  by_cases zero : r₁.k = M.empty
  · obtain ⟨P,F,U,β,C,B,w⟩ := cur.prepare o
    obtain ⟨_,px,ff,ue,_⟩ := w.1.resolve_right (fun h => h.1 zero)
    exact ⟨P,F,U,β,C,B,w,.inl ⟨zero,px,ff,ue⟩⟩
  have live := cur.live o
  have now := live.turn
  obtain ⟨_,_,delay⟩ := o.delay
  have sel := (o.plan.base.plan.run _ _ _ _ _ _ _ _ _ _ live.data now).2
  obtain ⟨r,τ,b,entry,high,law,_⟩ := sel zero
  obtain ⟨r',slot,P,H,ξ,β,C,B,pm,hl,base,tp,tx,dp,dx,cut⟩ :=
    cur.1.2.2.2.2.2.1 _ entry.prior
  have eq := unique_slot now.valid.toSitting slot.saved entry.atIndex.saved
  subst r' P H
  obtain ⟨mark,src⟩ := base.file o.seed o.stable o.tree o.ht slot.arity
  have de := (map_at e₁.dm mark.dom).symm.trans (map_at e₁.dm entry.marked.dom)
  subst ξ
  have start := src.source
  obtain ⟨_,_,room,_⟩ := start.2
  obtain ⟨ρ,L,Y,j,l,t,A,N,g,rd,br,lx,yx,jx,lc,tc,ac,ul,encl,hit,arrow,land,uj,ug,col,tests,z,D',S',ranks⟩ :=
    actual_odd now room start.stock cut start.1 law
  have cert := mounted cut tp tx dp dx start.1 rd br lx yx jx lc tc (ord_mem a₁.inc.1.1 rd) hit land
  obtain ⟨h,word⟩ := base.lifted o.seed delay o.stable o.ht now entry high cut rd encl lx arrow land ac col ug
  have ir := (ord_mem a₁.inc.1.1 rd).1 _ ranks.2.1 _ ranks.1
  exact ⟨N,h,_,z,D',S',⟨.inr ⟨zero,r,τ,b,_,β,C,B,_,entry,src,cut,high,ρ,L,Y,j,l,t,A,g,rd,br,lx,yx,
    jx,lc,tc,ac,ul,encl,hit,arrow,land,uj,ug,col,tests,ranks,d,u,R,μ,V,rfl,word⟩,
    .inr ⟨zero,entry.prior,C,Y,j,τ,ρ,l,t,L,g,land,rfl⟩,word,L,ρ,ranks⟩,
    .inr ⟨zero,entry.prior,_,_,τ,ρ,β,C,B,Y,j,l,t,L,g,rfl,rfl,entry.below,ir,cert,rfl⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

