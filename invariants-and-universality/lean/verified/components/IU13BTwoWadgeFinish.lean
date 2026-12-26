import IUBorelWadge
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.List.OfFn

namespace InvariantsUniversality.BT13B
open Set MeasureTheory GaleStewartGame
open InvariantsUniversality.BorelWadge
noncomputable section

abbrev Cantor := ℕ → Bool

def liftBits (x : Cantor) : Tape := fun n => (x n).toNat

def valid (e : List ℕ ≃ ℕ) : Set Tape :=
  {x | (∀ n, x n ≤ 1) ∧
    ∀ s t : List ℕ, s <+: t → x (e t) = 1 → x (e s) = 1}

def branches (e : List ℕ ≃ ℕ) : Set (Tape × Tape) :=
  {z | ∀ n : ℕ,
    z.1 (e (List.ofFn (fun j : Fin n => z.2 j.val))) = 1}

def WF (e : List ℕ ≃ ℕ) : Set Tape :=
  valid e \ (Prod.fst '' branches e)

def IF (e : List ℕ ≃ ℕ) : Set Tape := (WF e)ᶜ

def cantorWF (e : List ℕ ≃ ℕ) : Set Cantor :=
  liftBits ⁻¹' WF e

theorem continuous_liftBits : Continuous liftBits := by
  have h : Continuous Bool.toNat := continuous_of_discreteTopology
  exact continuous_pi fun n => h.comp (continuous_apply n)

theorem mem_projection_iff (e : List ℕ ≃ ℕ) (x : Tape) :
    x ∈ Prod.fst '' branches e ↔
      ∃ b : Tape, ∀ n : ℕ, x (e (List.ofFn (fun j : Fin n => b j.val))) = 1 := by
  constructor
  · rintro ⟨⟨y, b⟩, hb, rfl⟩
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨(x, b), hb, rfl⟩

/-- A nonbinary entry, a missing prefix, or a branch suffices, independently. -/
theorem mem_IF_iff (e : List ℕ ≃ ℕ) (x : Tape) :
    x ∈ IF e ↔
      ((∃ n, 1 < x n) ∨ ∃ s t : List ℕ, s <+: t ∧ x (e t) = 1 ∧ x (e s) ≠ 1) ∨
      ∃ b : Tape, ∀ n : ℕ, x (e (List.ofFn (fun j : Fin n => b j.val))) = 1 := by
  simp only [IF, WF, mem_compl_iff, mem_sdiff, valid, mem_ofPred_eq, not_and_or,
    not_forall, exists_prop, not_le, not_not, mem_projection_iff]

/-- The true bits form a prefix-closed tree with no infinite branch. -/
theorem mem_cantorWF_iff (e : List ℕ ≃ ℕ) (x : Cantor) :
    x ∈ cantorWF e ↔
      (∀ s t : List ℕ, s <+: t → x (e t) = true → x (e s) = true) ∧
      ¬ ∃ b : Tape, ∀ n : ℕ, x (e (List.ofFn (fun j : Fin n => b j.val))) = true := by
  simp only [cantorWF, mem_preimage, WF, mem_sdiff, valid, mem_ofPred_eq,
    mem_projection_iff, liftBits, Bool.toNat_le, forall_const, true_and, Bool.toNat_eq_one]

theorem valid_closed (e : List ℕ ≃ ℕ) : IsClosed (valid e) := by
  have hc (n : ℕ) : Continuous (fun x : Tape => x n) := continuous_apply n
  rw [valid, ofPred_and, ofPred_forall, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun n => ?_) (isClosed_iInter fun s => ?_)
  · exact (isClosed_discrete {a : ℕ | a ≤ 1}).preimage (hc n)
  · rw [ofPred_forall]
    refine isClosed_iInter fun t => ?_
    exact (isClosed_discrete {a : ℕ × ℕ | s <+: t → a.1 = 1 → a.2 = 1}).preimage
      ((hc (e t)).prodMk (hc (e s)))

theorem branches_closed (e : List ℕ ≃ ℕ) : IsClosed (branches e) := by
  -- Freeze each possible finite initial segment before evaluating the tree code.
  have h : branches e = ⋂ n : ℕ, ⋂ u : Fin n → ℕ,
      {z : Tape × Tape | (fun j : Fin n => z.2 j.val) = u →
        z.1 (e (List.ofFn u)) = 1} := by
    ext z
    simp [branches]
  rw [h]
  refine isClosed_iInter fun n => isClosed_iInter fun u => ?_
  have hc : Continuous (fun z : Tape × Tape => fun j : Fin n => z.2 j.val) :=
    continuous_pi fun j => (continuous_apply j.val).comp continuous_snd
  exact (isClosed_discrete {a : (Fin n → ℕ) × ℕ | a.1 = u → a.2 = 1}).preimage
    (hc.prodMk ((continuous_apply (e (List.ofFn u))).comp continuous_fst))

theorem IF_analytic (e : List ℕ ≃ ℕ) : AnalyticSet (IF e) := by
  rw [IF, WF, Set.compl_sdiff, union_eq_iUnion]
  apply AnalyticSet.iUnion
  intro b
  cases b
  · exact (valid_closed e).isOpen_compl.measurableSet.analyticSet
  · exact (branches_closed e).analyticSet.image_of_continuous continuous_fst

theorem sameStage_twoWadge_measurable
    (e : List ℕ ≃ ℕ) (A : Set Square)
    (p q : Player)
    (s : Strategy full p) (t : Strategy full q)
    (hs : s.pre.IsWinning (G := game (IF e) A))
    (ht : t.pre.IsWinning (G := game (IF e) Aᶜ))
    (hA : ¬ ∃ f : Cantor → Square,
      Continuous f ∧ cantorWF e = f ⁻¹' A)
    (hAc : ¬ ∃ f : Cantor → Square,
      Continuous f ∧ cantorWF e = f ⁻¹' Aᶜ) :
    MeasurableSet A := by
  have : PolishSpace Bool := inferInstance
  have hWF : WF e = (IF e)ᶜ := (compl_compl _).symm
  have hIF := IF_analytic e
  have hcomp : AnalyticSet Aᶜ := by
    cases p with
    | zero =>
      obtain ⟨g, hg, he⟩ := BorelWadge.from_zero s hs
      rw [he]
      exact AnalyticSet.preimage hIF hg
    | one =>
      obtain ⟨f, hf, he⟩ := BorelWadge.from_one s hs
      refine (hAc ⟨f ∘ liftBits, hf.comp continuous_liftBits, ?_⟩).elim
      rw [cantorWF, hWF, he]
      rfl
  have hself : AnalyticSet A := by
    cases q with
    | zero =>
      obtain ⟨g, hg, he⟩ := BorelWadge.from_zero t ht
      rw [compl_compl] at he
      rw [he]
      exact AnalyticSet.preimage hIF hg
    | one =>
      obtain ⟨f, hf, he⟩ := BorelWadge.from_one t ht
      refine (hA ⟨f ∘ liftBits, hf.comp continuous_liftBits, ?_⟩).elim
      rw [cantorWF, hWF, he, ← preimage_compl, compl_compl]
      rfl
  exact AnalyticSet.measurableSet_of_compl hself hcomp

end
end InvariantsUniversality.BT13B
