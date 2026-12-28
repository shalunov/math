import WindowBound1636

/-! Every ordinal below θ, including an ordinal not represented by a
constant name, admits a partial cover by Λ inside the model. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}

theorem partial_smaller {I : Obj U} (h : I ∈ card U theta) :
    ∃ G, Single I (card U lam) G ∧ Covers I (card U lam) G := by
  obtain ⟨i,rfl⟩ := onto U I
  let x : Name A := oname lam.ord
  have l : mem i (oname theta.ord) ≤
      ⨆ g, SetFormula.bankFunctionTruth i x g ⊓ SetFormula.bankCoverageTruth i x g := by
    rw [oname,checkedRoster_mem]
    refine iSup_le fun j => partial_cover (κ := lam) (a := j.toOrd.val) ?_ i
    rw [Mixed.successor]
    exact j.toOrd.property
  obtain ⟨g,hg⟩ := (witness U (cover_stable i x)).mp (U.up l h)
  obtain ⟨s,c⟩ := (both U).mp hg
  exact ⟨obj U g,(single_iff U ..).mpr s,(covers_iff U ..).mpr c⟩

def Avoid {V : Ultra A} (I B C D : Obj V) :=
  ∀ t ∈ I, ∀ x y z w, Link B t x y → Link C t y z → Link C t y w → ¬ Test3 D t x z w

def Displays {V : Ultra A} (I B C D P : Obj V) :=
  ∀ S ∈ power (card V nu), ∃ t ∈ I, ∃ a, PatternAt B C D P S t a

def LowerPatterns {V : Ultra A} (P : Obj V) :=
  ∀ I ∈ card V theta, ∀ B C D, Avoid I B C D → ¬ Displays I B C D P

def Reindexed {V : Ultra A} (I J G B T H : Obj V) :=
  ∀ j z, Edge H j z ↔ j ∈ J ∧ z ∈ T ∧ ∃ i ∈ I, Edge G j i ∧ Edge B i z

theorem reindex_relation (I J G B T : Obj U) : ∃ H, Reindexed I J G B T H := by
  obtain ⟨i,rfl⟩ := onto U I
  obtain ⟨g,rfl⟩ := onto U G
  obtain ⟨b,rfl⟩ := onto U B
  let Q (V : Ultra A) (j z : Obj V) :=
    ∃ w ∈ obj V i, Edge (obj V g) j w ∧ Edge (obj V b) w z
  have l (j z : Name A) : Local (fun V => Q V (obj V j) (obj V z)) := by
    unfold Q
    open SectionName in
      exact Local.ex fun w => ((raw w).belongs (raw i)).and
        (((raw g).edge (raw j) (raw w)).and ((raw b).edge (raw w) (raw z)))
  obtain ⟨H,_,e⟩ := Local.relation (Q := Q) l U J T
  exact ⟨H,e⟩

theorem Reindexed.at {I J G B T H j i : Obj U} (r : Reindexed I J G B T H)
    (s : Single I J G) (hj : j ∈ J) (hi : i ∈ I) (e : Edge G j i) (z : Obj U) :
    Edge H j z ↔ z ∈ T ∧ Edge B i z := by
  rw [r,and_iff_right hj]
  refine and_congr_right fun _ => ⟨?_,fun h => ⟨_,hi,e,h⟩⟩
  rintro ⟨w,hw,ew,p⟩
  rw [s j hj i hi w hw ⟨e,ew⟩]
  exact p
end IU.Model1636.Extension
