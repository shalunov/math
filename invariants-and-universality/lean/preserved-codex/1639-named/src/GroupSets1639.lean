import FirstGraph1639

/-! Unordered W-name sets of arbitrary new group hosts. A group is
represented by one subset of the tagged union of the domain roster
and the multiplication roster, with a separate name for each arrow.
The size test is the public Boolean-valued graph test. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing EastonBV EastonBV.Name IU1631 IU1632
namespace IU1639.NamedGroup
universe u
variable {κ μ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
  {p q : B} {V M H : Name B} {t : Bool}

abbrev GroupKey (κ : Cardinal.{u}) := Slot κ ⊕ Triple κ

def storeGroup (A : Table κ B) : Name B := asSet (Sum.elim A.1 A.2)

def readGroup (κ : Cardinal.{u}) (G : Name B) : Table κ B :=
  (fun i => coeff (GroupKey κ) G (.inl i),fun t => coeff (GroupKey κ) G (.inr t))

theorem read_store (A : Table κ B) : readGroup κ (storeGroup A) = A := by
  unfold readGroup storeGroup
  rw [asSet_read]
  rfl

theorem match_group {G H : Name B} (κ : Cardinal.{u}) (h : p ≤ beq G H) :
    Match p (readGroup κ G) (readGroup κ H) := by
  rw [beq_iff] at h
  have aux (x : Name B) : Same p (mem x G) (mem x H) :=
    le_antisymm (le_inf inf_le_left (mem_congr_set (h.trans inf_le_left)))
      (le_inf inf_le_left (mem_congr_set (h.trans inf_le_right)))
  exact ⟨fun _ => aux _,fun _ => aux _⟩

def hostTest (t : Bool) (R : ℕ → B) (A : Table κ B) : B :=
  if t then modelTest R A else groupTest A

theorem host_iff {A : Table κ B} {R : ℕ → B} :
    p ≤ hostTest t R A ↔ p ≤ groupTest A ∧ (t = true → p ≤ modelTest R A) := by
  cases t
  · simp [hostTest]
  · exact ⟨fun h => ⟨h.trans inf_le_left,fun _ => h⟩,fun h => h.2 rfl⟩

def readMap (κ : Cardinal.{u}) (Z : Name B) : Arrow κ B :=
  fun i j => coeff (Slot κ × Slot κ) Z (i,j)

def WcoversGroups (t : Bool) (κ : Cardinal.{u}) (V : Name B) (μ : Cardinal.{u})
    (M : Name B) : B :=
  Raw.smallValue M μ ⊓
    (⨅ H : Name B, mem H M ⇨
      ⨆ A : Table κ B, beq H (storeGroup A) ⊓ hostTest t (readLaws V) A) ⊓
    ⨅ D : Name B, ⨅ G : Name B, modelTest (readLaws V) (table κ D G) ⇨
      ⨆ H : Name B, mem H M ⊓
        ⨆ Z : Name B, arrowTest (table κ D G) (readGroup κ H) (readMap κ Z)

def WfamilyGroups (t : Bool) (κ : Cardinal.{u}) (V : Name B) (μ : Cardinal.{u}) : B :=
  ⨆ M : Name B, WcoversGroups t κ V μ M

theorem Wvalid (h : p ≤ WcoversGroups t κ V μ M) (hh : p ≤ mem H M) :
    p ≤ hostTest t (readLaws V) (readGroup κ H) := by
  have ht := down ((h.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ H)) hh
  refine split_join ht fun A q _ hq => ?_
  have eq := match_group κ (hq.trans inf_le_left)
  rw [read_store] at eq
  cases t
  · exact eq.group.flip.le le_rfl (hq.trans inf_le_right)
  · exact (eq.model _).flip.le le_rfl (hq.trans inf_le_right)

theorem Wextract (hp : ⊥ < p) (h : p ≤ WcoversGroups t κ V μ M) :
    ∃ L : Slot μ → Table κ B, (∀ j, p ≤ hostTest t (readLaws V) (L j)) ∧
      Covers p κ (readLaws V) L := by
  obtain ⟨e,he,hcover⟩ := Raw.enumerate hp (h.trans (inf_le_left.trans inf_le_left))
  refine ⟨fun j => readGroup κ (e j),fun j => Wvalid h (he j),?_⟩
  apply covers_names.mpr
  intro D G
  let A := table κ D G
  let r := p ⊓ modelTest (readLaws V) A
  have hr : r ≤ p := inf_le_left
  have hc := le_himp_iff.mp (((h.trans inf_le_right).trans (iInf_le _ D)).trans (iInf_le _ G))
  refine split_join hc fun H q hq hm => ?_
  have hj := (le_inf (hq.trans hr) (hm.trans inf_le_left)).trans (hcover H)
  refine split_join hj fun j s hs heq => le_iSup_of_le j ?_
  exact split_join (hs.trans (hm.trans inf_le_right)) fun Z _ hu hz =>
    le_iSup_of_le Z (((match_group κ heq).target A (readMap κ Z)).le hu hz)

end IU1639.NamedGroup
