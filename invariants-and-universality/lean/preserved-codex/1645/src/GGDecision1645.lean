import GroundTest1645
import ReflectionUltra

/-! Lift operations depending on finitely many Boolean entries.
Each ultrafilter is used only on finite meets. An arbitrary mixed
input must first be localized to one of its pieces. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.GG
open Cardinal IU1631 IU1632
open scoped Classical
universe u
variable {B I X : Type u} [CompleteBooleanAlgebra B] {p q : B}

theorem check (h : ∀ U : Ultra B, U.holds p → U.holds q) : p ≤ q := by
  by_contra hn
  have hn' : ⊥ < p ⊓ qᶜ := bot_lt_iff_ne_bot.mpr (fun e =>
    hn (disjoint_compl_right_iff.mp (disjoint_iff.mpr e)))
  obtain ⟨U,hU⟩ := Ultra.through hn'
  exact (U.neg q).mp (U.up inf_le_right hU) (h U (U.up inf_le_left hU))

def bits (A : I → B) (U : Ultra B) (i : I) : Bool := decide (U.holds (A i))

theorem bits_eq (A : I → B) (U : Ultra B) (i : I) :
    bits A U i = true ↔ U.holds (A i) := decide_eq_true_iff

def cell (A : I → B) (s : Finset I) (σ : I → Bool) : B :=
  ⨅ i : s, if σ i then A i else (A i)ᶜ

theorem cell_at (A : I → B) (s : Finset I) (U : Ultra B) :
    U.holds (cell A s (bits A U)) := by
  let e := (Fintype.equivFin s).symm
  unfold cell
  rw [← e.surjective.iInf_comp]
  apply U.finite
  intro i
  split
  · exact (bits_eq A U _).mp ‹_›
  · exact (U.neg _).mpr fun h => ‹¬ bits A U _ = true› ((bits_eq A U _).mpr h)

theorem cell_apart (A : I → B) {s : Finset I} {σ τ : I → Bool}
    (h : ¬ ∀ i ∈ s, σ i = τ i) : Disjoint (cell A s σ) (cell A s τ) := by
  obtain ⟨i,hi,he⟩ := not_forall.mp h |>.imp fun _ ha => not_imp.mp ha
  have hσ : cell A s σ ≤ if σ i then A i else (A i)ᶜ :=
    iInf_le (fun k : s => if σ k then A k else (A k)ᶜ) ⟨i,hi⟩
  have hτ : cell A s τ ≤ if τ i then A i else (A i)ᶜ :=
    iInf_le (fun k : s => if τ k then A k else (A k)ᶜ) ⟨i,hi⟩
  refine Disjoint.mono hσ hτ ?_
  cases hs : σ i <;> cases ht : τ i <;> simp_all
  · exact disjoint_compl_left
  · exact disjoint_compl_right

def chooseCell (A : I → B) (s : Finset I) : Index B (I → Bool) :=
  (Index.select (cell A s) (b := ⊤) (check fun U _ =>
    U.up (le_iSup _ (bits A U)) (cell_at A s U))).choose

theorem chooseCell_le (A : I → B) (s : Finset I) (σ : I → Bool) :
    (chooseCell A s).piece σ ≤ cell A s σ := by
  unfold chooseCell
  simpa only [top_inf_eq] using (Index.select (cell A s) (b := ⊤)
    (check fun U _ => U.up (le_iSup _ (bits A U)) (cell_at A s U))).choose_spec σ

/-- A finite truth table produces a single mixed output. -/
def sample (A : I → B) (s : Finset I) (f : (I → Bool) → X) : Index B X :=
  (chooseCell A s).mix fun σ => Test.atom (f σ)

theorem sample_at (A : I → B) (s : Finset I) (f : (I → Bool) → X)
    (hf : ∀ σ τ, (∀ i ∈ s, σ i = τ i) → f σ = f τ) (U : Ultra B) :
    U.holds ((sample A s f).piece (f (bits A U))) := by
  apply U.up _ (cell_at A s U)
  conv_lhs => rw [← inf_top_eq (cell A s (bits A U)),← (chooseCell A s).total,inf_iSup_eq]
  refine iSup_le fun σ => ?_
  by_cases h : ∀ i ∈ s, bits A U i = σ i
  · rw [hf _ _ h,← Test.atom_at (sample A s f)]
    exact inf_le_right.trans ((chooseCell A s).mix_at (fun τ => Test.atom (f τ)) σ)
  · exact ((cell_apart A h).mono le_rfl (chooseCell_le A s σ)).le_bot.trans bot_le

end IU1645.GG
end
#print axioms IU1645.GG.sample_at
