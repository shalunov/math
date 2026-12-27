import IU8111Graph

/-! Independent scoped conclusions for §8.11.1. In ZF+DC we stop at
the countable-section projection, without positing its Borelness or
determinacy of the resulting board in the scoped conclusion. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}


def Escape (M : Model.{u}) (F : M.obj) (p : Plays M) :=
  ∃ r : Real M, Witnesses M F (p,r)

def WinSet (M : Model.{u}) (W : M.obj) (p : Plays M) :=
  ∃ z, pairPlay (M:=M) p.1.val p.2.val z ∧ M.mem z W

theorem board_borel {F W : M.obj} {k a : N M} (w : Board M F k a W)
    (h : (plays M).Borel (Escape M F)) : (plays M).Borel (WinSet M W) := by
  let R := fun z => ¬ LegalPlay k a (val M (firstObj M z))
  have d : D (base M) R :=
    (legalD (Num.const k) (Num.const a) (FnV.rd (fstD (V.root M)))).neg
  have e (p : Plays M) : R ((plays M).addr p) ↔ ¬ LegalPlay k a p.1.val := by
    change (¬LegalPlay k a (val M (firstObj M (M.ordered (graphOf p.1.val)
      (graphOf p.2.val))))) ↔ _
    rw [fst_pair,p.1.2.graph.fun_eq]
  have c : (plays M).Borel (fun p => ¬ Escape M F p) := by
    intro S σ
    obtain ⟨E,m,j⟩ := h S σ
    obtain ⟨H,l,f⟩ := (plays M).select_event (P:=fun z => ¬ M.mem z E)
      ((V.root M).mem (V.const E)).neg
    exact ⟨H,⟨l,σ.negate E m H l f⟩,fun p => (f p).trans (not_congr (j p))⟩
  have g := Chart.closed_inter c (legal_closed M k a) d e
  have t : WinSet M W = (fun p : Plays M => ¬ Escape M F p ∧ ¬ ¬ LegalPlay k a p.1.val) := by
    funext p
    apply propext
    exact (w.2 p.1.val p.2.val p.1.2 p.2.2).trans
      ⟨fun x => ⟨x.2,not_not.mpr x.1⟩,fun x => ⟨not_not.mp x.2,x.1⟩⟩
  rw [t]
  exact g

theorem checked_scope_8_11_1 (M : Model.{u}) :
    (AD M → ∀ F : M.obj,
      ∃ r : Real M, HasCut r (Delta M F) ∧
        ∃ c : Real M, ∀ b, TLe c b → HasCut r (Content M F b)) ∧
    (DC M → ∀ F : M.obj, BorelIncidence M F → Sections M F →
      (∃ c : Real M, ∀ b, TLe c b → ∀ k a, Delta M F k a → Content M F b k a) ∧
      (triple M).Borel (Witnesses M F) ∧
      (∀ p : Plays M, AtMostCountable M (fun r => Witnesses M F (p,r))) ∧
      ∀ k a, ∃ W, Board M F k a W) :=
  ⟨fun ad => cone_content_internal_ad M ad,fun dc F h g =>
    ⟨cone_content_internal_dc_upper M dc F,witnesses_borel F h,
      witnesses_countable F g,board_exists M F⟩⟩
end IU8111
