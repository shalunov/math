import IU13BMountNearWrite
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

theorem read (a₀ : Materials M δ W θ Tower νL Pool Par) (ht : M.mem (M.succ η) (M.succ θ))
    (dh : M.mem δ η) (ad : M.mem α δ) (ina : Inaccessible M α) (da : M.mem d α)
    (qw : M.mem q M.omega) (lang : LanguageRow a₀ q d C) (bu : M.mem B (M.app Tower (M.succ η)))
    (response : CoversFront M (M.app Tower (M.succ η)) δ
      (M.ordered (key a₀ q) (ticket a₀ α d B)) p a query) :
    ∃ h, M.Map h M.omega (M.app Tower η) ∧ Includes M p q a h ∧
      Loom.typeTruth M C (M.app a₀.sats η) h B := by
  obtain ⟨A,_,kept,test⟩ := response
  obtain ⟨L,lu,ξ,xu,b,bl,S,su,D,du,lo,v,hits,row⟩ := ticket_iff.mp test
  obtain ⟨rfl,rfl⟩ := Materials.identify_low (a₀ := a₀) ht lu xu lo
  have tr := a₀.lev.trans a₀.ord (below_top (below_le a₀.ord ht (at_top _ _)))
  obtain ⟨h,pk,_⟩ := Scope.unpack tr v
  have cert : FixedRow a₀ _ α d q h B := ⟨b,S,D,bl,su,du,bu,v,pk,row⟩
  obtain ⟨hm,F,lang',truth⟩ := cert.read ht dh ad ina da qw
  rw [lang.unique lang']
  exact ⟨h,hm,fun _ iq => (contains_iff tr pk qw).mp hits _ (kept _ iq),truth⟩

theorem carry (kw : M.mem k M.omega) (vm : M.Map V k Γ) (gm : M.Map g M.omega U)
    (tu : NativeRule6Tuple M Tree V k νL g)
    (same : ∀ i, M.mem i (M.succ (M.succ k)) → M.app a i = M.app g i)
    (holds : Includes M (M.succ (M.succ k)) (M.succ (M.succ j)) a h) :
    Carries M Tree V νL j h := by
  have old (i z) (hi : M.mem i (M.succ (M.succ k))) (hit : M.atPair g i z) : Shows M j h z := by
    rw [←map_at gm hit,←same _ hi]
    exact holds _ hi
  refine ⟨old _ _ (below_top (zero_successor kw)) tu.1,old _ _ (at_top _ _) tu.2.2,?_⟩
  intro z zv
  obtain ⟨i,ik,rfl⟩ := vm.1 _ zv
  exact old _ _ (below_top (succ_lt kw ik)) (tu.2.1 _ _ ik (vm.2 _ ik).2)

end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
