import Lower922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open JPCube

def col (i : ℕ) := pair i.unpair.1 i.unpair.2.unpair.1
def place (r c j : ℕ) := pair r (column c j)

theorem col_infinite : ColumnInfinite col := by
  intro i
  have inj : Function.Injective (place i.unpair.1 i.unpair.2) := by
    intro j k h
    simpa [place,column] using congrArg (fun b : ℕ => b.unpair.2.unpair.2) h
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨j,rfl⟩
  show col _ = i
  simp [col,place,column]

theorem recursive_col : RecursiveColumns col :=
  recursiveColumns_of_computable (Primrec₂.natPair.comp pl (pl.comp pr)).to_comp

noncomputable def toQ (a : JPCube.Cantor) (U : Set ℕ) : Q :=
  fun r k => assignment a U (pair r k)

theorem mask_toQ (a : JPCube.Cantor) (U : Set ℕ) : mask (toQ a U) = assignment a U := by
  funext k
  simp [mask,toQ]

theorem toQ_condition {a : JPCube.Cantor} {U : Set ℕ} (h : LocalFree col U) :
    Condition (toQ a U) := by
  intro r c m
  obtain ⟨i,⟨hi,hc⟩,hn⟩ := (h (pair r c)).exists_notMem_finite
    ((Set.finite_lt_nat m).image (place r c))
  have he : col i = pair r c := hc
  have hp : place r c i.unpair.2.unpair.2 = i := by
    have e := congrArg Nat.unpair he
    simp only [col,unpair_pair,Prod.mk.injEq] at e
    simp [place,column,← e.1,← e.2]
  refine ⟨i.unpair.2.unpair.2,le_of_not_gt (fun l => hn ⟨_,l,hp⟩),?_⟩
  unfold toQ
  rw [show pair r (column c i.unpair.2.unpair.2) = i from hp]
  simp [assignment,hi]

theorem toQ_ext (a : JPCube.Cantor) (U : Set ℕ) (w : W) :
    w ∈ Ext (toQ a U) ↔ CubeTrace.flatten w ∈ cube a U := by
  constructor
  · intro h i hi
    have e := h i.unpair.1 i.unpair.2
    simpa [toQ,assignment,hi,CubeTrace.flatten,eq_comm] using e
  intro h r k
  by_cases hi : pair r k ∈ U
  · exact .inl (by simp [toQ,assignment,hi])
  have e := h _ hi
  simp only [CubeTrace.flatten,unpair_pair] at e
  exact .inr (by simp [toQ,assignment,hi,e])

theorem free_mask {A : Set JPCube.Cantor}
    (ha : LightfaceDelta11 A) (ht : ¬IsMeagre A ∨ 0 < fairHaar A) :
    ∃ q : Q, Condition q ∧ Hyperarithmetic (mask q) ∧
      ∀ w ∈ Ext q, CubeTrace.flatten w ∈ A := by
  obtain ⟨c,m⟩ := (printed_free_bits_4_9_1 col_infinite).2 ha recursive_col
  obtain ⟨a,U,hf,hc,hh⟩ := ht.elim c m
  exact ⟨toQ a U,toQ_condition hf,by rwa [mask_toQ],
    fun w hw => hc ((toQ_ext a U w).mp hw)⟩

theorem saturated_fiber {P : W → X → Prop} {y : X} {A : Set JPCube.Cantor}
    (hi : ∀ u v, F u v → P u = P v)
    (he : ∀ w, CubeTrace.flatten w ∈ A ↔ P w y)
    (ha : LightfaceDelta11 A) (ht : ¬IsMeagre A ∨ 0 < fairHaar A) :
    ∃ q : Q, Condition q ∧ Hyperarithmetic (mask q) ∧ ∀ w ∈ D q, P w y := by
  obtain ⟨q,hq,hh,hc⟩ := free_mask ha ht
  refine ⟨q,hq,hh,fun w hw => ?_⟩
  obtain ⟨v,hv,h⟩ := saturation.mp hw
  rw [hi _ _ h]
  exact (he v).mp (hc v hv)

end IU922
