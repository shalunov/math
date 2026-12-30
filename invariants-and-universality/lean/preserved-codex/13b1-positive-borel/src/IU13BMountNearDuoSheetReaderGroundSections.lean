import IU13BMountNearDuoSheetReaderSections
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
theorem ground_sections (inc : Inaccessible M δ) (lev : levels M δ W)
    (sub : M.sub (M.app W δ) U) :
    SectionTables M U (M.app W δ) := by
  intro X xx Y _ j _ jm D dd A aa
  obtain ⟨I,r⟩ := M.cut X (M.env D) (fun s => M.sub (s 0) (s 1)) (by sets16410)
  change PowAt M X D I at r
  have ii := Rule5.rank_subset_mem lev xx (show M.sub I X from fun _ m => ((r _).mp m).1)
  have pa := Rule5.rank_power_mem inc lev aa
  obtain ⟨E,er⟩ := M.relate I (M.power A) (push j (M.env A))
    (fun s => ∃ B, M.atPair (s 2) (s 0) B ∧
      ∀ i, M.mem i (s 1) ↔ M.mem i (s 3) ∧ M.mem i B) (by sets16410)
  change M.Rel I (M.power A) E (fun x y => ∃ B, M.atPair j x B ∧
    ∀ i, M.mem i y ↔ M.mem i A ∧ M.mem i B) at er
  obtain ⟨em,ee⟩ := er.map (by
    intro x xi
    have xu := ((r _).mp xi).1
    obtain ⟨C,cc⟩ := M.cut A (M.env (M.app j x)) (fun s => M.mem (s 0) (s 1)) (by sets16410)
    change ∀ i, M.mem i C ↔ M.mem i A ∧ M.mem i (M.app j x) at cc
    refine ⟨C,(M.laws.power_spec _ _).mpr (fun _ h => ((cc _).mp h).1),
      ⟨_,(jm.2 _ xu).2,cc⟩,?_⟩
    rintro T _ ⟨B,xb,bb⟩
    rw [←map_at jm xb] at bb
    exact M.laws.ext _ _ (fun i => (bb i).trans (cc i).symm))
  refine ⟨E,Rule5.rank_map_mem inc lev ii pa em,I,sub _ ii,_,sub _ pa,fun x _ => r x,
    fun y _ => M.laws.power_spec A y,em,?_⟩
  intro x xi y _ xy s _ xs i ia
  obtain ⟨B,xb,bb⟩ := ee _ xi
  rw [←map_at em xy,←map_at jm xs]
  rw [←map_at jm xb] at bb
  exact (bb _).trans (and_iff_right ia)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
