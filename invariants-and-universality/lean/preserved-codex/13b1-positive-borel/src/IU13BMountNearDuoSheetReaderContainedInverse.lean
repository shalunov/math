import IU13BMountNearDuoSheetReaderResidentMap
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


variable {W₂ : M.obj}
variable (c₁ : Counted M X A₀ B f)

include ex c₁ in
theorem Counted.at_regular (cf : M.Cofinality β β) (db : M.mem δ β) (v : levels M β W₂)
    (a : M.mem (M.app W₂ β) A₀) :
    let P := M.app W₂ β
    ∃ j n, Elementary M (M.app f P) P j ∧ M.mem j P ∧ M.mem n P ∧
      M.Map n (M.app f P) M.omega ∧ M.InjOn n (M.app f P) ∧
      (∀ x, M.mem x A₀ → M.mem x P → M.app j (M.app f x) = x) ∧
      ∀ x, M.mem x (M.app f P) → M.mem (M.app j x) A₀ ∧ M.app f (M.app j x) = x := by
  obtain ⟨_,_,level,_⟩ := ex.data.seed.anchor
  have c := level.cut
  obtain ⟨V',lev⟩ := a₁.stages.restrict a₁.inc.1.1 c.below
  have low := Counted.low ex c₁
  rw [a₁.stages.agree lev a₁.inc.1.1 (below_top c.below) (at_top _ _)] at low
  have sub := c₁.cut.transitive _ (c₁.cut.maps.1.2 _ a).1
  have fp := Rule5.rank_subset_mem lev low sub
  obtain ⟨n,m,inj⟩ := c₁.small a
  have np := Rule5.rank_map_mem c.strong lev fp (Rule5.rank_omega_mem c.strong lev) m
  have db' := cf.1.1.1 _ db _ c.below
  have eq := v.agree lev cf.1.1 (below_top db') (at_top _ _)
  rw [←eq] at fp np
  have lo := v.mono cf.1.1 (at_top _ _) db'
  obtain ⟨j,el,up,down⟩ := c₁.inverse a
  have base := (original_room a₁.inc cf v db db).work
  exact ⟨_,_,el,local_map ex.ok base (lo _ fp) (lo _ np) el.1 m inj,lo _ np,m,inj,up,down⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


