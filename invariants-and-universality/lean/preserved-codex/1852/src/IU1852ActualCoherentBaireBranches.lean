import IU1852ActualBaireCylinderChildren

open Set Filter Function TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

structure ActualHurewiczNode (P : Set Cantor) (Φ : BaireCode→Cantor) where
  word : BaireWord
  large : ¬ SmallIn P (Φ '' word.cylinder)

namespace BaireWord

def extend (s : BaireWord) (j : ℕ) : ℕ :=
  if h : j<s.1 then s.2 ⟨j,h⟩ else 0

theorem extend_mem (s : BaireWord) : s.extend∈s.cylinder := by
  intro j
  simp only [extend,dite_eq_left j.isLt]

end BaireWord

namespace ActualHurewiczNode

variable {P : Set Cantor} {Φ : BaireCode→Cantor}

/-- A choice of exactly the printed children at one actual source cylinder. -/
structure Split (N : ActualHurewiczNode P Φ) where
  exterior : Cantor
  outside : exterior∉P
  window : ℕ→Set Cantor
  clopen : ∀ n,IsClopen (window n)
  near : ∀ n,window n⊆prefixNeighborhood exterior n
  disjoint : Pairwise (fun i j => Disjoint (window i) (window j))
  child : ℕ→ActualHurewiczNode P Φ
  longer : ∀ n,N.word.1<(child n).word.1
  nested : ∀ n,(child n).word.cylinder⊆N.word.cylinder
  image_inside : ∀ n,Φ '' (child n).word.cylinder⊆window n

noncomputable def split {K : Set Cantor} (hK : IsClosed K) (hPK : P⊆K)
    (hCont : Continuous Φ) (hRange : range Φ=P) (N : ActualHurewiczNode P Φ) : Split N :=
  Classical.choice (show Nonempty (Split N) from by
    obtain ⟨p,_,hpP,V,C,hV,hDis,hC⟩ :=
      actual_nonsmall_baire_children hK hPK hCont hRange N.word N.large
    exact ⟨⟨p,hpP,V,fun n => (hV n).1,fun n => (hV n).2,hDis,
      fun n => ⟨C n,(hC n).2.2.2⟩,fun n => (hC n).1,
      fun n => (hC n).2.1,fun n => (hC n).2.2.1⟩⟩)

def root (hRange : range Φ=P) (hLarge : ¬ SmallIn P P) : ActualHurewiczNode P Φ where
  word := BaireWord.take (fun _ => 0) 0
  large := by
    have e : (BaireWord.take (fun _ => 0) 0).cylinder=univ :=
      Set.eq_univ_of_forall (fun _ i => Fin.elim0 i)
    rwa [e,image_univ,hRange]

variable (D : (N : ActualHurewiczNode P Φ)→Split N) (R : ActualHurewiczNode P Φ)

def nodeAlong (x : BaireCode) : ℕ→ActualHurewiczNode P Φ
  | 0 => R
  | n+1 => (D (nodeAlong x n)).child (x n)

theorem nodeAlong_congr {x y : BaireCode} (n : ℕ)
    (h : y∈(BaireWord.take x n).cylinder) : nodeAlong D R y n=nodeAlong D R x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun j => h ⟨j.val,Nat.lt_succ_of_lt j.isLt⟩)
    change (D (nodeAlong D R y n)).child (y n)=(D (nodeAlong D R x n)).child (x n)
    rw [e,show y n=x n from h (Fin.last n)]

theorem nodeAlong_len (x : BaireCode) (n : ℕ) : n≤(nodeAlong D R x n).word.1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    exact (Nat.succ_le_succ ih).trans ((D (nodeAlong D R x n)).longer (x n))

theorem nodeAlong_nested (x : BaireCode) {n m : ℕ} (h : n≤m) :
    (nodeAlong D R x m).word.cylinder⊆(nodeAlong D R x n).word.cylinder := by
  induction m with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact subset_rfl
  | succ m ih =>
    by_cases e : n=m+1
    · subst n
      exact subset_rfl
    · have hn : n≤m := Nat.le_of_lt_succ (lt_of_le_of_ne h e)
      exact ((D (nodeAlong D R x m)).nested (x m)).trans (ih hn)

def sourceLimit (x : BaireCode) : BaireCode :=
  fun j => (nodeAlong D R x (j+1)).word.extend j

theorem sourceLimit_mem (x : BaireCode) (n : ℕ) :
    sourceLimit D R x∈(nodeAlong D R x n).word.cylinder := by
  intro j
  let m := max n (j.val+1)
  let w := (nodeAlong D R x m).word.extend
  have hw : w∈(nodeAlong D R x m).word.cylinder := BaireWord.extend_mem _
  have h1 := (nodeAlong_nested D R x (le_max_left n (j.val+1)) hw) j
  have h2 := (nodeAlong_nested D R x (le_max_right n (j.val+1)) hw)
    (⟨j.val,(Nat.lt_succ_self j.val).trans_le (nodeAlong_len D R x (j.val+1))⟩ :
      Fin (nodeAlong D R x (j.val+1)).word.1)
  change (nodeAlong D R x (j.val+1)).word.extend j.val = _
  have hExt := BaireWord.extend_mem (nodeAlong D R x (j.val+1)).word
    (⟨j.val,(Nat.lt_succ_self j.val).trans_le (nodeAlong_len D R x (j.val+1))⟩ :
      Fin (nodeAlong D R x (j.val+1)).word.1)
  exact hExt.trans (h2.symm.trans h1)

theorem sourceLimit_continuous : Continuous (sourceLimit D R) := by
  apply continuous_pi
  intro j
  rw [continuous_def]
  intro O _
  apply isOpen_iff_mem_nhds.2
  intro x hx
  refine Filter.mem_of_superset
    ((BaireWord.cylinder_isOpen _).mem_nhds (BaireWord.self_mem_take x (j+1))) ?_
  intro y hy
  change (nodeAlong D R y (j+1)).word.extend j∈O
  rw [nodeAlong_congr D R (j+1) hy]
  exact hx

def branchInP (hRange : range Φ=P) (x : BaireCode) : P :=
  ⟨Φ (sourceLimit D R x),hRange.subset (mem_range_self (sourceLimit D R x))⟩

theorem branchInP_continuous (hRange : range Φ=P) (hCont : Continuous Φ) :
    Continuous (branchInP D R hRange) :=
  (hCont.comp (sourceLimit_continuous D R)).subtype_mk (fun x => (branchInP D R hRange x).property)

theorem branchInP_mem_window (hRange : range Φ=P) (x : BaireCode) (n : ℕ) :
    (branchInP D R hRange x).val∈(D (nodeAlong D R x n)).window (x n) :=
  (D (nodeAlong D R x n)).image_inside (x n)
    ⟨sourceLimit D R x,sourceLimit_mem D R x (n+1),rfl⟩

theorem branchInP_injective (hRange : range Φ=P) :
    Injective (branchInP D R hRange) := by
  intro x y he
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have e := nodeAlong_congr D R i (x:=x) (y:=y)
      (fun j => (ih j.val j.isLt).symm)
    have hx := branchInP_mem_window D R hRange x i
    have hy := branchInP_mem_window D R hRange y i
    rw [e,← he] at hy
    by_contra hn
    exact Set.disjoint_left.1 ((D (nodeAlong D R x i)).disjoint hn) hx hy

#print axioms sourceLimit_mem
#print axioms branchInP_injective

end ActualHurewiczNode

end InvariantsUniversality.Return.CountableSeparation
