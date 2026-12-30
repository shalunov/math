import IU13BMountNearDuoSheetReaderLiftTest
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

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

variable (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
variable (sel : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F H g v ξ π)

variable (it : Iterated M Clock (M.app V μ) U G L O J T A F)

variable {A₀ F₀ R₀ : M.obj}


include ex in
theorem Execution.index_cut :
    RegularCut M (M.app V μ) M.omegaOne W (M.app W M.omegaOne) ∧
      M.mem (M.app W M.omegaOne) (M.app W d) := by
  obtain ⟨_,_,level,_⟩ := ex.data.seed.anchor
  have h := ex.test_range.hist
  have d₁ := level.cut.strong.one
  have sub i (k : M.mem i (M.succ M.omegaOne)) : M.mem i (M.succ d) :=
    below_top (((M.mem_succ _ _).mp k).elim (h.ord.1 _ d₁ _) (fun e => e.symm ▸ d₁))
  have c := M.regular_one
  have v := a₁.stages
  have lo := level.cut.below
  have w := M.laws.omegaOne_spec.2.1
  obtain ⟨_,map⟩ := v.1
  have dc := a₁.inc.1.1.1 _ lo _ d₁
  exact ⟨⟨⟨h.trans,c.1.1,h.trans _ h.height _ d₁,h.book,fun i k => h.level i (sub i k)⟩,
    (map.2 _ (below_top dc)).2,regular_limit c w,fun f _ m co => c.2.2 _ w ⟨f,m,co⟩⟩,
    (v.2 _ (below_top lo) _).mpr ⟨_,d₁,fun _ e => e⟩⟩

include ex in
theorem Execution.fixed_indexes (qz : M.mem q (M.app V μ)) :
    ∃ I, Calculus.TruthCodes M (M.app V μ) q (M.app W M.omegaOne) I := by
  have r := ex.data.seed.room
  have cf := r.cm
  have s := initial_stock cf (cf.1.1.1 _ r.dm _ a₁.inc.2.1) r.lev
  have cut := ex.index_cut.1
  exact Calculus.truth_codes s.toLocal s.bounds qz cut.inner s cut M.laws.omegaOne_spec.2.1

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
