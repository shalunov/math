import IU1637NamedIndex
import IU1637Binary

/-!
# Small named families of binary relations

The index bound and the square size are independent.  Entries can repeat
or coincide on parts of the Boolean context.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
universe u
namespace IU1637.Normal
open Cardinal EastonGround EastonBV EastonBV.Name IU1637Cohen IU1631 IU1632

variable {P : Type u} [Preorder P] {c μ : Cardinal.{u}} {p : PosetRO P}
  {M L : Name (PosetRO P)}

/-- A nonempty set of named binary relations with the actual Boolean size test. -/
def family (c μ : Cardinal.{u}) (M : Name (PosetRO P)) : PosetRO P :=
  Raw.smallValue M μ ⊓ ⨅ X, mem X M ⇨ valid c X

theorem family_index (hp : ⊥ < p) (h : p ≤ family c μ M) :
    ∃ L : Name (PosetRO P), Indexing μ p M L ∧ ∀ i : Carrier μ, p ≤ valid c (Raw.read L i) := by
  obtain ⟨L, hL⟩ := named_index hp (h.trans inf_le_left)
  refine ⟨L, hL, fun i => ?_⟩
  exact (le_inf le_rfl (hL.member i)).trans
    (le_himp_iff.mp ((h.trans inf_le_right).trans (iInf_le _ (Raw.read L i))))

theorem Indexing.mono (h : Indexing μ p M L) {q : PosetRO P} (hq : q ≤ p) :
    Indexing μ q M L :=
  ⟨hq.trans h.reads, fun i => hq.trans (h.member i),
    fun X => (inf_le_inf_right _ hq).trans (h.full X)⟩

/-- Replace all entries on the same context, preserving the original set name. -/
theorem Indexing.replace (h : Indexing μ p M L) (e : Carrier μ → Name (PosetRO P))
    (he : ∀ i : Carrier μ, p ≤ beq (Raw.read L i) (e i)) : Indexing μ p M (graph e) := by
  have eq (i : Carrier μ) : p ≤ beq (Raw.read L i) (Raw.read (graph e) i) :=
    (le_inf (he i) (le_top.trans ((graph_read e i).ge.trans_eq (beq_symm _ _)))).trans
      (beq_trans _ _ _)
  refine ⟨le_top.trans (Raw.family_graph e).1.ge, fun i => ?_, fun X => ?_⟩
  · exact (le_inf (eq i) (h.member i)).trans (mem_congr_item _ _ _)
  · rw [h.exact, inf_iSup_eq]
    exact iSup_mono fun i => (le_inf inf_le_right (inf_le_left.trans (eq i))).trans
      (beq_trans _ _ _)

/-- A nonempty list of arbitrary matrices gives a named set of the claimed
size and a single index name reading back each matrix exactly. -/
theorem matrix_family (A : Carrier μ → Table P c) (j : Carrier μ) :
    ∃ M L : Name (PosetRO P), family c μ M = ⊤ ∧ Indexing μ ⊤ M L ∧
      ∀ i : Carrier μ, matrix c (Raw.read L i) = A i := by
  choose e hv he using fun i => matrix_code (A i)
  refine ⟨namedFamilyValues e, graph e, top_unique (le_inf (range_small e j).ge ?_),
    ⟨(Raw.family_graph e).1.ge, fun i => ?_, fun X => ?_⟩, fun i => ?_⟩
  · refine le_iInf fun X => le_himp_iff.mpr ?_
    rw [top_inf_eq, range_mem]
    exact iSup_le fun i => valid_congr (beq_symm X (e i)).le (le_top.trans (hv i).ge)
  · rw [range_mem]
    exact le_iSup_of_le i (graph_read e i).ge
  · rw [top_inf_eq, range_mem]
    exact iSup_mono fun i => (le_inf le_rfl
      (le_top.trans ((graph_read e i).ge.trans_eq (beq_symm _ _)))).trans (beq_trans _ _ _)
  · funext k l
    have hm := matrix_congr c (graph_read e i).ge k l
    rw [top_inf_eq, top_inf_eq, he i] at hm
    exact hm

end IU1637.Normal
