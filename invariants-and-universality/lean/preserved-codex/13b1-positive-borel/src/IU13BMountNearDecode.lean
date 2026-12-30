import IU13BMountNearEncode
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

theorem prev_unique (o : M.Ordinal β) (eq : M.succ β = M.succ x) : x = β := by
  have h := at_top M x
  rw [←eq] at h
  rcases (M.mem_succ _ _).mp h with lt|rfl
  · have v := at_top M β
    rw [eq] at v
    rcases (M.mem_succ _ _).mp v with l|rfl
    · exact (not_self M β (o.1 _ lt _ l)).elim
    exact rfl
  exact rfl

theorem read (e : Equipped a₀ Tree Subtype High Cap)
    (ht : M.mem (M.succ (M.succ β)) (M.succ θ)) (db : M.mem δ β)
    (kw : M.mem k M.omega) (wt : M.mem w e.atoms.types)
    (response : CoversFront M (M.app Tower (M.succ (M.succ β))) δ
      (M.ordered (key a₀ k) w) p a query) :
    M.atPair e.atoms.arity w (M.succ (M.succ k)) ∧
    ∃ h, M.Map h M.omega (M.app Tower (M.succ β)) ∧ Includes M p (M.succ (M.succ k)) a h ∧
      Indexed M k h ∧ M.app h (M.succ k) = β ∧
      Loom.typeTruth M (M.app e.lang w) (M.app a₀.sats (M.succ β)) h (M.app e.payload w) := by
  obtain ⟨A,_,kept,test⟩ := response
  obtain ⟨d,term,word,q,B,rfl,l,_,α,_,Sm,_,Vd,_,rfl,rfl,small,
    L,lu,η,xu,b,bl,S,su,D,du,lo,v,hits,idx,⟨z,zl,eq,read⟩,row⟩ := query_iff.mp test
  obtain ⟨ad,ina,da,rfl,rfl⟩ := (small_iff a₀ ht (below_top (below_top db))).mp small
  obtain ⟨rfl,rfl⟩ := Materials.identify_low (a₀ := a₀) ht lu xu lo
  have bt := below_top (below_le a₀.ord ht (at_top _ _))
  have tr := a₀.lev.trans a₀.ord bt
  have bo := ord_mem a₀.ord (below_le a₀.ord bt (at_top _ _))
  obtain rfl := prev_unique bo eq
  have sw := M.laws.infinity.1.2 _ kw
  have qw := M.laws.infinity.1.2 _ sw
  obtain ⟨h,pk,_⟩ := Scope.unpack tr v
  have wu := Face.level_subset a₀ ht (below_top (below_top db)) _ (e.sub _ wt)
  rw [word] at wu
  have tru := a₀.lev.trans a₀.ord ht
  have bu := (ordered_parts tru (ordered_parts tru wu).2).2
  have cert : FixedRow a₀ _ α d (M.succ (M.succ k)) h B := ⟨b,S,D,bl,su,du,bu,v,pk,row⟩
  obtain ⟨hm,F,lang,truth⟩ := cert.read ht (below_top db) ad ina da qw
  have sub : M.sub B a₀.codes := fun _ b => ((lang _).mp ((truth _).mp b).1).1.1
  change w = Rule5.token M d (M.succ k) B at word
  obtain ⟨_,dom,ar,pay⟩ := e.tokens _ _ _ (a₀.inc.1.1.1 _ ad _ da) sw sub (word ▸ e.sub _ wt)
  rw [←word] at dom ar pay
  have other : LanguageRow a₀ (M.succ (M.succ k)) d (M.app e.lang w) := e.langs _ _ _ wt dom ar
  refine ⟨ar,h,hm,fun _ iq => (contains_iff tr pk qw).mp hits _ (kept _ iq),
    (listed_iff tr (Face.nat_subset a₀ bt (below_top db)) pk kw).mp idx,
    value_unique tr (hm.2 _ sw).1 zl (pk.2 _ sw) read,?_⟩
  rw [other.unique lang,map_at e.pm pay]
  exact truth

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
