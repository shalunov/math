import IU13BMountNearDuoSheetReaderPairedLocal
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
theorem SliceTable.apply (m₀ : SliceTable M X P j D A E)
    (sx : M.mem S X) (sd : M.sub S D) :
    M.atPair E S (M.app E S) := by
  obtain ⟨I,J,ps,_,em⟩ := m₀.table
  exact (em.2 _ ((ps _).mpr ⟨sx,sd⟩)).2

theorem SliceTable.edge (m₀ : SliceTable M X P j D A E) (sc : M.atPair E S C) :
    M.mem S X ∧ ∀ i, M.mem i A → (M.mem i C ↔ M.mem i (M.app j S)) := by
  obtain ⟨I,J,ps,_,em⟩ := m₀.table
  obtain ⟨sx,sd⟩ := (ps _).mp (pair_domain em sc).1
  rw [←map_at em sc]
  exact ⟨sx,fun i ia => (m₀.read _ sx sd i).trans (and_iff_right ia)⟩

theorem SliceTable.pair (m₀ : SliceTable M X P j D I E) (p : M.Product ρ ρ I)
    (s : M.atPair E S C) (u : M.mem a ρ) (v : M.mem b ρ) :
    M.atPair C a b ↔ M.atPair (M.app j S) a b :=
  (m₀.edge s).2 _ ((p _).mpr ⟨a,b,u,v,rfl⟩)

theorem SliceTable.row (m₀ : SliceTable M X P j D J E) (p : M.Product ρ ρ I) (q : M.Product I ρ J)
    (s : M.atPair E S C) {v₀ : Neeman.Row M} (u₀ : Within M ρ v₀) :
    Neeman.Hit M C v₀ ↔ Neeman.Hit M (M.app j S) v₀ :=
  (m₀.edge s).2 _ ((q _).mpr ⟨_,_,(p _).mpr ⟨_,_,u₀ 0,u₀ 1,rfl⟩,u₀ 2,rfl⟩)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
