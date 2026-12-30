import IU13BMountNearDuoSheetReaderForwarded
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
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}
variable {π : M.obj}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)
variable (cur : Recorded p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ X f h₀ r₁ i models labels)
variable (keep : ChartHistory p₀ Γ Catalog d (M.app V μ) f h₀ r₁.n i models labels charts)

include o cur keep in
theorem Recorded.retained_support :
    ∃ P F U β C B π,
      FoundWord p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i models labels P F U β C B ∧
      JoinedOdd p₀ (M.app V μ) X f h₀ models labels charts i P F U r₁ ∧
      ∀ H, M.sub U H → Forwarded p₀ (M.app V μ) X f h₀ i models labels charts r₁ P F H π := by
  by_cases pad : r₁.k = M.empty
  · obtain ⟨P,F,U,β,C,B,word,prev⟩ := cur.joined o keep
    obtain ⟨_,eq,eq',_⟩ := prev.resolve_right (fun h => h.1 pad)
    exact ⟨P,F,U,β,C,B,M.empty,word,prev,fun _ _ =>
      ⟨⟨M.empty,.inl ⟨pad,rfl,eq,eq'⟩⟩,fun pos => (pos pad).elim⟩⟩
  have live := cur.live o
  have atX := live.turn
  obtain ⟨r,τ,b,entry,high,law,_⟩ :=
    (o.plan.base.plan.run _ _ _ _ _ _ _ _ _ _ live.data atX).2 pad
  obtain ⟨r',slot,P,H,ξ,β,C,B,pm,hl,base,tp,tx,dp,dx,cut⟩ :=
    cur.1.2.2.2.2.2.1 _ entry.prior
  have eq := unique_slot atX.valid.toSitting slot.saved entry.atIndex.saved
  subst r' P H
  obtain ⟨mark,src⟩ := base.file o.seed o.stable o.tree o.ht slot.arity
  have de := (map_at e₁.dm mark.dom).symm.trans (map_at e₁.dm entry.marked.dom)
  subst ξ
  have start := src.source
  obtain ⟨_,_,room,_⟩ := start.2
  obtain ⟨ρ,L,Y,j,l,t,A,N,g,rd,br,lx,yx,jx,lc,tc,ac,ul,encl,hit,arrow,land,uj,ug,col,tests,z,D',S',ranks⟩ :=
    actual_odd atX room start.stock cut start.1 law
  have cert := mounted cut tp tx dp dx start.1 rd br lx yx jx lc tc (ord_mem a₁.inc.1.1 rd) hit land
  have ir := (ord_mem a₁.inc.1.1 rd).1 _ ranks.2.1 _ ranks.1
  have activated := supported a₁.inc.1.1 entry.below ir cert encl tests
  have old (nz : r₁.l ≠ M.empty) :
      ChartAt e₁ Γ Catalog d (M.app V μ) (M.app models r₁.l) (M.app labels r₁.l)
        (M.app charts r₁.l) r.k r.s r.t r.w := by
    obtain ⟨r',s',_,_,_,rfl,rfl,rfl,row⟩ := keep.2 _ entry.prior nz
    have same := unique_slot atX.valid.toSitting s'.saved entry.atIndex.saved
    subst r'
    exact row
  obtain ⟨_,_,delay⟩ := o.delay
  obtain ⟨h,comp,word⟩ := chart_lift base o.seed old delay o.stable o.ht atX entry high cut rd
    encl lx arrow land ac col ug
  refine ⟨N,h,_,z,D',S',g,⟨.inr ⟨pad,r,τ,b,_,β,C,B,_,entry,src,cut,high,ρ,L,Y,j,l,t,A,g,rd,br,lx,yx,
    jx,lc,tc,ac,ul,encl,hit,arrow,land,uj,ug,col,tests,ranks,d,u,R,μ,V,rfl,word⟩,
    .inr ⟨pad,entry.prior,C,Y,j,τ,ρ,l,t,L,g,land,rfl⟩,word,L,ρ,ranks⟩,
    .inr ⟨pad,entry.prior,_,_,_,τ,ρ,β,C,B,Y,j,l,t,L,g,rfl,rfl,rfl,entry.below,ir,cert,rfl,comp,
      r,slot,entry.marked.dom,entry.pred,entry.exceeds⟩,?_⟩
  exact fun _ sub =>
    ⟨⟨M.empty,.inr ⟨pad,entry.prior,_,_,_,τ,ρ,β,C,B,Y,j,l,t,L,rfl,rfl,rfl,entry.below,ir,cert,
      sub,comp,r,slot,entry.marked.dom,entry.pred,entry.exceeds⟩⟩,fun _ => ⟨τ,activated⟩⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


