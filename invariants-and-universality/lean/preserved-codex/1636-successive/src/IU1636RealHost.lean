import IU1636RealList

/-! The same decoder on all final real arguments. Factor maps use
canonical local indices and therefore respect local equality themselves.
No assumption on the number of external real names is made. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1633 EastonBV EastonBV.Name
open IU1633.Names RealCount
variable {A : Type} [CompleteBooleanAlgebra A]

def LocalMap (f : RealName A → RealName A) : Prop :=
  ∀ p x y, Agree p x y → Agree p (f x) (f y)

def LocalTable (T : (Fin 2 → RealName A) → RealName A) : Prop :=
  ∀ p x y, (∀ k, Agree p (x k) (y k)) → Agree p (T x) (T y)

def RealHost (W : Name A) : Prop :=
  LocalTable (readRows (test (I := Fin 2) W)) ∧
  ∀ T : (Fin 2 → RealName A) → RealName A, LocalTable T →
    ∃ f : Fin 2 → RealName A → RealName A, (∀ k, LocalMap (f k)) ∧
      ∀ x, T x = readRows (test W) (fun k => f k (x k))

theorem canonical (h : RealList A) :
    ∃ f : Labels → RealName A, ∃ c : RealName A → Index A Labels,
      (∀ x i, Agree ((c x).piece i) x (f i)) ∧
      (∀ p x y, Agree p x y → ∀ i, p ⊓ (c x).piece i ≤ (c y).piece i) := by
  obtain ⟨f,hf⟩ := h
  have ht (x : RealName A) : (⨆ i, first f x i) = ⊤ := by
    have small (i : Labels) : coincide x (f i) ≤ ⨆ j, first f x j := by
      refine wellFounded_lt.induction (C := fun k => coincide x (f k) ≤ ⨆ j, first f x j) i ?_
      intro k ih
      have he : earlier f x k ≤ ⨆ j, first f x j := iSup_le fun j => ih j.val j.property
      exact sup_inf_inf_compl.symm.trans_le
        (sup_le (inf_le_right.trans he) (le_iSup (first f x) k))
    obtain ⟨a,ha⟩ := hf x
    exact top_unique (a.total.ge.trans (iSup_le fun i => (below.mpr (ha i)).trans (small i)))
  let c (x : RealName A) : Index A Labels :=
    ⟨first f x, ht x, by
      intro i j h
      rcases lt_or_gt_of_ne h with h'|h'
      · exact firstDisjoint f x h'
      · exact (firstDisjoint f x h').symm⟩
  exact ⟨f,c,fun x i => below.mp inf_le_left, fun _ _ _ h i => firstMono f h i⟩

theorem all_reals (h : RealList A) {W : Name A} (hw : NamedDecoder W) : RealHost W := by
  obtain ⟨s,c,hs,hc⟩ := canonical h
  have hl : LocalTable (readRows (test (I := Fin 2) W)) :=
    fun p x y h n => test_ext W p _ _ (fun k j => h k (Nat.pair n j))
  refine ⟨hl,fun T hT => ?_⟩
  obtain ⟨g,hg⟩ := hw.2.2.2.2 (fun x => T (fun k => s (x k)))
  let f (k : Fin 2) (x : RealName A) := paste (g k) (c x)
  refine ⟨f,?_,fun x => funext fun n => ?_⟩
  · intro k p x y hxy n
    refine le_antisymm (pieces_cases (c x) fun i => ?_) (pieces_cases (c y) fun i => ?_)
    · rw [inf_right_comm, paste_at (g k) (c x) i inf_le_right n,
        ← paste_at (g k) (c y) i (hc p x y hxy i) n]
      exact inf_le_inf_right _ inf_le_left
    · rw [inf_right_comm, paste_at (g k) (c y) i inf_le_right n,
        ← paste_at (g k) (c x) i (hc p y x (fun j => (hxy j).symm) i) n]
      exact inf_le_inf_right _ inf_le_left
  · refine by_cases_index (c (x 0)) fun i => by_cases_index (c (x 1)) fun j => ?_
    let a : Square := fun k => if k = 0 then i else j
    let p := (c (x 1)).piece j ⊓ (c (x 0)).piece i
    have hp (k : Fin 2) : p ≤ (c (x k)).piece (a k) := by
      fin_cases k
      · exact inf_le_right
      · exact inf_le_left
    have e₁ := hT p x (fun k => s (a k)) (fun k => restrictAgree (hs _ _) (hp k)) n
    rw [hg a] at e₁
    have e₂ := hl p (fun k => f k (x k)) (fun k => g k (axis k a))
      (fun k => paste_at _ _ _ (hp k)) n
    rw [← inf_assoc,← inf_assoc]
    exact e₁.trans e₂.symm
end IU.Model1636.Steps
