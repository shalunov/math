import IUGregoryActualCanonicalPrefixTail

namespace InvariantsUniversality.GregoryFragment
open Set Function Filter Topology MeasureTheory
open InvariantsUniversality.GregoryCollapse
open scoped Classical Topology

/-- Every nonempty open set in each physical stream has a point
outside an arbitrary finite list of previously used reals. -/
def ActualFreshColumnSupplies (A : ℕ → Set Cantor) : Prop :=
  ∀ c<3,∀ U : Set Cantor,IsOpen U → U.Nonempty →
    ∀ F : Set Cantor,F.Finite → ∃ x∈U,x∈A c ∧ x∉F

structure ActualFairPrefix (A : ℕ → Set Cantor) where
  row : CollapseCondition Cantor
  valid : ∀ i : Fin row.width,row.read i∈A (i.val%3)

namespace ActualFairPrefix
variable {A : ℕ → Set Cantor}

def empty : ActualFairPrefix A := ⟨CollapseCondition.empty,fun i=>Fin.elim0 i⟩

def snoc (p : ActualFairPrefix A) (a : Cantor)
    (fresh : a∉range p.row.read) (hA : a∈A (p.row.width%3)) : ActualFairPrefix A where
  row := p.row.snoc a fresh
  valid := by
    intro i
    by_cases old : i.val < p.row.width
    · obtain ⟨_,h⟩ := CollapseCondition.old_slot (p.row.snoc_le a fresh) i.val old
      change (p.row.snoc a fresh).read i = p.row.read ⟨i.val,old⟩ at h
      rw [h]
      exact p.valid ⟨i.val,old⟩
    · have e : i = Fin.last p.row.width := Fin.ext (by
        have bound := i.isLt
        change i.val < p.row.width+1 at bound
        change i.val = p.row.width
        omega)
      rw [e,p.row.snoc_new_slot a fresh]
      exact hA

theorem snoc_le (p : ActualFairPrefix A) (a : Cantor)
    (fresh : a∉range p.row.read) (hA : a∈A (p.row.width%3)) :
    (p.snoc a fresh hA).row ≤ p.row := p.row.snoc_le a fresh

/-- Fill finitely many new slots with distinct actual payloads in
their required stream and individual basic open sets. -/
theorem extend_in_boxes (fresh : ActualFreshColumnSupplies A) (p : ActualFairPrefix A)
    (box : ℕ → Set Cantor) (good : ∀ i,IsOpen (box i) ∧ (box i).Nonempty) (m : ℕ) :
    ∃ q : ActualFairPrefix A, q.row ≤ p.row ∧ q.row.width = p.row.width+m ∧
      ∀ i : Fin q.row.width,p.row.width ≤ i.val → q.row.read i∈box (i.val-p.row.width) := by
  induction m with
  | zero =>
    exact ⟨p,le_rfl,(Nat.add_zero _).symm,fun i hi => (not_le_of_gt i.isLt hi).elim⟩
  | succ m ih =>
    obtain ⟨q,hqp,hW,hbox⟩ := ih
    obtain ⟨a,ha,hA,new⟩ := fresh (q.row.width%3) (Nat.mod_lt _ (by decide))
      (box m) (good m).1 (good m).2 (range q.row.read) (finite_range _)
    let r := q.snoc a new hA
    have leq : r.row ≤ q.row := q.snoc_le a new hA
    refine ⟨r,leq.trans hqp,congrArg (fun z => z+1) hW,?_⟩
    intro i hp
    by_cases hi : i.val<q.row.width
    · obtain ⟨_,h⟩ := CollapseCondition.old_slot leq i.val hi
      change r.row.read i = q.row.read ⟨i.val,hi⟩ at h
      rw [h]
      exact hbox ⟨i.val,hi⟩ hp
    · have e : i = Fin.last q.row.width := Fin.ext (by
        have bound := i.isLt
        change i.val < q.row.width+1 at bound
        change i.val = q.row.width
        omega)
      rw [e]
      change (q.row.snoc a new).read (Fin.last q.row.width)∈box (q.row.width-p.row.width)
      rw [q.row.snoc_new_slot a new,hW,Nat.add_sub_cancel_left]
      exact ha

theorem extend_to_at_least (fresh : ActualFreshColumnSupplies A) (p : ActualFairPrefix A) (n : ℕ) :
    ∃ q : ActualFairPrefix A,q.row≤p.row ∧ n≤q.row.width := by
  obtain ⟨q,hle,hW,_⟩ := extend_in_boxes fresh p (fun _=>univ)
    (fun _=>⟨isOpen_univ,Set.univ_nonempty⟩) n
  exact ⟨q,hle,by omega⟩

def Has (p : ActualFairPrefix A) (c : ℕ) (a : Cantor) : Prop :=
  ∃ i : Fin p.row.width,i.val%3=c ∧ p.row.read i=a

theorem has_of_extension {p q : ActualFairPrefix A} (e : q.row ≤ p.row)
    {c : ℕ} {a : Cantor} (h : p.Has c a) : q.Has c a := by
  obtain ⟨i,hi,ha⟩ := h
  obtain ⟨hWidth,he⟩ := CollapseCondition.old_slot e i.val i.isLt
  exact ⟨⟨i.val,hWidth⟩,hi,he.trans ha⟩

theorem extend_has (fresh : ActualFreshColumnSupplies A)
    (apart : ∀ i j,i<3→j<3→i≠j→Disjoint (A i) (A j))
    (p : ActualFairPrefix A) (c : ℕ) (hc : c<3) (a : Cantor) (ha : a∈A c) :
    ∃ q : ActualFairPrefix A,q.row ≤ p.row ∧ q.Has c a := by
  have readExisting (t : ActualFairPrefix A) (h : a∈range t.row.read) : t.Has c a := by
    obtain ⟨i,e⟩ := h
    refine ⟨i,?_,e⟩
    by_contra ne
    exact (Set.disjoint_left.mp (apart _ c (Nat.mod_lt _ (by decide)) hc ne))
      (e ▸ t.valid i) ha
  let m := 3*(p.row.width+1)+c
  have hmp : p.row.width ≤ m := by omega
  obtain ⟨q,hq,hW,_⟩ := extend_in_boxes fresh p (fun _=>univ)
    (fun _=>⟨isOpen_univ,Set.univ_nonempty⟩) (m-p.row.width)
  have wm : q.row.width=m := by omega
  by_cases existsOld : a ∈ range q.row.read
  · exact ⟨q,hq,readExisting q existsOld⟩
  · have eq : q.row.width%3=c := by omega
    let r := q.snoc a existsOld (eq.symm ▸ ha)
    refine ⟨r,(q.snoc_le a existsOld _).trans hq,Fin.last q.row.width,eq,?_⟩
    exact q.row.snoc_new_slot a existsOld

theorem prefixRead_of_extension {p q : ActualFairPrefix A} (e : q.row ≤ p.row)
    {z : ValueList} (h : actualPrefixRead q.row z) : actualPrefixRead p.row z := by
  intro i
  obtain ⟨width,tr⟩ := CollapseCondition.old_slot e i.val i.isLt
  exact (h ⟨i.val,width⟩).trans tr

theorem extend_into_open_test (fresh : ActualFreshColumnSupplies A)
    (U : ℕ → Set ValueList) (good : ActualArrayHasGoodSections U A)
    (p : ActualFairPrefix A) (j : ℕ) :
    ∃ q : ActualFairPrefix A,q.row≤p.row ∧
      ∀ z : ValueList,actualPrefixRead q.row z → z∈U j := by
  let S : Set ValueList := {z | actualArrayPrefixJoin p.row.width (p.row.read,z)∈U j}
  have hS : IsOpen S ∧ Dense S := good j p.row p.valid
  obtain ⟨z,hz⟩ := hS.2.nonempty
  obtain ⟨n,boxes,hboxes,inside⟩ := actual_array_open_prefix_box S hS.1 hz
  let extBox (i : ℕ) := if h : i<n then boxes ⟨i,h⟩ else univ
  have gBox (i : ℕ) : IsOpen (extBox i) ∧ (extBox i).Nonempty := by
    by_cases h : i<n
    · simpa only [extBox,dite_eq_left h] using
        And.intro (hboxes ⟨i,h⟩).1 ⟨z i,(hboxes ⟨i,h⟩).2⟩
    · simp [extBox,h]
  obtain ⟨q,hqp,hW,readBox⟩ := extend_in_boxes fresh p extBox gBox n
  refine ⟨q,hqp,fun t ht => ?_⟩
  let tail (i : ℕ) := t (p.row.width+i)
  have tailIn : tail ∈ S := by
    refine inside tail fun i => ?_
    let k : Fin q.row.width := ⟨p.row.width+i.val,by rw [hW]; exact Nat.add_lt_add_left i.isLt _⟩
    have rv := readBox k (Nat.le_add_right _ _)
    have eq : k.val-p.row.width=i.val := by
      simp [k]
    rw [eq] at rv
    have read := ht k
    change tail i.val = q.row.read k at read
    simpa only [read,extBox,dite_eq_left i.isLt] using rv
  have old := actualPrefixRead_as_join p.row t (prefixRead_of_extension hqp ht)
  exact old ▸ tailIn

end ActualFairPrefix
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualFairPrefix.extend_into_open_test
#print axioms InvariantsUniversality.GregoryFragment.ActualFairPrefix.extend_has
