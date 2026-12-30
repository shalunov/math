import IU13BMountSlotEvaluator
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


theorem delta_transfer (wt : M.mem w e.atoms.types) (ar : M.atPair e.atoms.arity w (M.succ q))
    (qw : M.mem q M.omega) (at₀ : M.mem α (M.succ θ))
    (gm : M.Map g M.omega (M.app Tower α))
    (first : Loom.typeTruth M (M.app e.lang w) (M.app a₀.sats α) g (M.app e.payload w))
    (hit : M.mem δ (M.app g q))
    (ht : M.mem η (M.succ θ)) (fm : M.Map f M.omega (M.app Tower η))
    (other : Loom.typeTruth M (M.app e.lang w) (M.app a₀.sats η) f (M.app e.payload w)) :
    M.mem δ (M.app f q) ∧ M.mem δ η := by
  obtain ⟨_,_,_,_,row⟩ := delta_row a₀ qw
  have lang := e.plain wt ar row.token row.plain
  have z := (first _).mpr ⟨lang,(row.evaluate at₀ gm).mpr hit⟩
  have de := (row.evaluate ht fm).mp ((other _).mp z).2
  exact ⟨de,Rule5.ordinal_in_actual_rank a₀.ord a₀.lev ht a₀.inc.1.1
    (a₀.lev.trans a₀.ord ht _ (fm.2 _ qw).1 _ de)⟩

theorem high_transfer (sv : RuleSeven e)
    (wt : M.mem w e.atoms.types) (ar : M.atPair e.atoms.arity w (M.succ q))
    (qw : M.mem q M.omega) (at₀ : M.mem α (M.succ θ)) (da : M.mem δ α)
    (gm : M.Map g M.omega (M.app Tower α))
    (first : Loom.typeTruth M (M.app e.lang w) (M.app a₀.sats α) g (M.app e.payload w))
    (high : M.atPair e.atoms.high w q) (cap : M.atPair e.atoms.cap w q)
    (ht : M.mem η (M.succ θ)) (fm : M.Map f M.omega (M.app Tower η))
    (other : Loom.typeTruth M (M.app e.lang w) (M.app a₀.sats η) f (M.app e.payload w)) :
    Tall M (M.app Tower η) δ (M.app f M.empty) (M.app f q) ∧ η = triple M (M.app f q) := by
  have hit := ((e.seven sv wt ar qw at₀ da gm first).1.mp high).2.1
  have dh := (delta_transfer wt ar qw at₀ gm first hit ht fm other).2
  have tests := e.seven sv wt ar qw ht dh fm other
  exact ⟨tests.1.mp high,actual_height a₀.ord a₀.lev ht (tests.2.mp cap).2⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
