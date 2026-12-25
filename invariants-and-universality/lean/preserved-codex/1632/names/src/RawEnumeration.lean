import RawChoice

/-! Proposition 16.3.2, line 3206. Enumerate a forced nonempty set of
size at most κ by κ, allowing repetitions. The graph in the size bound
only has to be functional on its relevant pairs and cover the set. -/
noncomputable section
namespace IU1632.Raw
open EastonBV EastonBV.Name Cardinal
universe u
variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Nonemptiness together with the public Boolean graph test for size at most κ. -/
def smallValue (A : Name B) (κ : Cardinal.{u}) : B :=
  (⨆ x : Name B, mem x A) ⊓ ⨆ G : Name B,
    SetFormula.bankFunctionTruth A (check (ordPreset κ.ord)) G ⊓
    SetFormula.bankCoverageTruth A (check (ordPreset κ.ord)) G

/-- Use the graph wherever a value exists. Elsewhere a default member
witnesses the possibility of padding the enumeration. -/
private theorem paddedEntry {p : B} {A d : Name B} (hd : p ≤ mem d A) (G i : Name B) :
    ∃ e : Name B, p ≤ mem e A ∧
      ∀ x, p ⊓ (mem x A ⊓ mem (pair i x) G) ≤ mem (pair i e) G := by
  let D := ⨆ x : Name B, mem x A ⊓ mem (pair i x) G
  let F (x : Name B) := mem x A ⊓ (D ⇨ mem (pair i x) G)
  have localF : ∀ x y, beq x y ⊓ F x ≤ F y := by
    intro x y
    have hpair : beq x y ≤ beq (pair i x) (pair i y) :=
      pair_congr (by rw [beq_refl]; exact le_top) le_rfl
    refine le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
      (mem_congr_item x y A)) (le_himp_iff.mpr ?_)
    exact (le_inf (inf_le_left.trans (inf_le_left.trans hpair))
      ((le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right)) inf_le_right).trans
        himp_inf_le)).trans (mem_congr_item _ _ G)
  obtain ⟨e, he⟩ := maximum F localF
  have h : p ≤ F e := by
    rw [he]
    have hD : D ≤ ⨆ x, F x := iSup_mono fun x => le_inf inf_le_left
      (le_himp_iff.mpr (inf_le_left.trans inf_le_right))
    calc
      p = p ⊓ D ⊔ p ⊓ Dᶜ := sup_inf_inf_compl.symm
      _ ≤ _ := sup_le (inf_le_right.trans hD) (le_iSup_of_le d (le_inf
        (inf_le_left.trans hd) (le_himp_iff.mpr
          ((inf_le_inf_right _ inf_le_right).trans (compl_inf_eq_bot.le.trans bot_le)))))
  refine ⟨e, h.trans inf_le_left, fun x => ?_⟩
  exact (inf_le_inf_left p (le_iSup (fun y => mem y A ⊓ mem (pair i y) G) x)).trans
    (le_himp_iff.mp (h.trans inf_le_right))

/-- On one piece, read the covering graph at each checked ordinal. -/
private theorem enumerateGraph {p : B} {A d G : Name B} {κ : Cardinal.{u}}
    (hd : p ≤ mem d A) (hf : p ≤ SetFormula.bankFunctionTruth A (check (ordPreset κ.ord)) G)
    (hc : p ≤ SetFormula.bankCoverageTruth A (check (ordPreset κ.ord)) G) :
    ∃ e : κ.ord.ToType → Name B, (∀ i, p ≤ mem (e i) A) ∧
      ∀ x : Name B, p ⊓ mem x A ≤ ⨆ i, beq x (e i) := by
  let j (i : κ.ord.ToType) : Name B := check (ordLabel κ.ord i)
  choose e he hg using fun i => paddedEntry hd G (j i)
  refine ⟨e, he, fun x => ?_⟩
  have cover : p ⊓ mem x A ≤
      allNameSome (check (ordPreset κ.ord)) (fun k => mem (pair k x) G) :=
    le_himp_iff.mp (hc.trans (iInf_le _ x))
  rw [allNameSome_checkOrdinal _ _ (predicate_graph G x)] at cover
  apply (le_inf le_rfl cover).trans
  rw [inf_iSup_eq]
  refine iSup_le fun i => le_iSup_of_le i ?_
  have hi := hf.trans (iInf_le _ (j i))
  rw [show mem (j i) (check (ordPreset κ.ord)) = ⊤ from checkedRoster_mem_at κ.ord i,
    top_himp] at hi
  have hx := le_himp_iff.mp (hi.trans (iInf_le _ x))
  have hy := le_himp_iff.mp (hx.trans (iInf_le _ (e i)))
  refine (le_inf (le_inf inf_le_left (inf_le_left.trans (inf_le_left.trans (he i))))
    (le_inf inf_le_right ?_)).trans (le_himp_iff.mp hy)
  exact (le_inf (inf_le_left.trans inf_le_left)
    (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).trans (hg i x)

/-- Enumeration below the given condition. A single partition chooses
the graph for all coordinates, and each coordinate is mixed along it. -/
theorem enumerate {p : B} {A : Name B} {κ : Cardinal.{u}} (_hp : ⊥ < p)
    (hs : p ≤ smallValue A κ) :
    ∃ e : κ.ord.ToType → Name B, (∀ i, p ≤ mem (e i) A) ∧
      ∀ x : Name B, p ⊓ mem x A ≤ ⨆ i, beq x (e i) := by
  have : Nonempty (Name B) := ⟨A⟩
  obtain ⟨d, hd⟩ := maximum (fun x => mem x A) (fun x y => mem_congr_item x y A)
  have hmem : p ≤ mem d A := (hs.trans inf_le_left).trans_eq hd.symm
  obtain ⟨I, a, G, hG⟩ := choosePieces (fun g : Name B =>
    SetFormula.bankFunctionTruth A (check (ordPreset κ.ord)) g ⊓
    SetFormula.bankCoverageTruth A (check (ordPreset κ.ord)) g) (hs.trans inf_le_right)
  choose e he hc using fun t => enumerateGraph (κ := κ) (G := G t)
    (inf_le_left.trans hmem) ((hG t).trans inf_le_left) ((hG t).trans inf_le_right)
  let E (i : κ.ord.ToType) := mix a.piece (fun t => e t i)
  have eq (t : I) (i : κ.ord.ToType) : a.piece t ≤ beq (e t i) (E i) :=
    (mix_at a.piece (fun t => e t i) (fun _ _ h => a.apart h) t).trans_eq (beq_symm _ _)
  have parts : p = ⨆ t, p ⊓ a.piece t := by rw [← inf_iSup_eq, a.total, inf_top_eq]
  refine ⟨E, fun i => ?_, fun x => ?_⟩
  · rw [parts]
    exact iSup_le fun t => (le_inf (inf_le_right.trans (eq t i)) (he t i)).trans
      (mem_congr_item _ _ _)
  · rw [parts, iSup_inf_eq]
    refine iSup_le fun t => (le_inf (hc t x) (inf_le_left.trans inf_le_right)).trans ?_
    rw [iSup_inf_eq]
    exact iSup_mono fun i => (inf_le_inf_left _ (eq t i)).trans (beq_trans _ _ _)

end IU1632.Raw

#print axioms IU1632.Raw.enumerate
