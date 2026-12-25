import IU1852ActualNonSmallCore

open Set Filter Function TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

theorem isClopen_prefixNeighborhood (p : Cantor) (n : ℕ) :
    IsClopen (prefixNeighborhood p n) := by
  refine ⟨?_,isOpen_prefixNeighborhood p n⟩
  have e : prefixNeighborhood p n = ⋂ k : Fin n,coordCylinder k.val (p k.val) := by
    ext q
    constructor
    · exact fun h => mem_iInter.2 (fun k => h k.val k.isLt)
    · exact fun h k hk => mem_iInter.1 h ⟨k,hk⟩
  rw [e]
  exact isClosed_iInter fun k => (isClopen_coordCylinder k.val (p k.val)).isClosed

def exteriorRing (p : Cantor) (k : ℕ) : Set Cantor :=
  prefixNeighborhood p k \ prefixNeighborhood p (k+1)

theorem exteriorRing_isClopen (p : Cantor) (k : ℕ) : IsClopen (exteriorRing p k) :=
  (isClopen_prefixNeighborhood p k).inter (isClopen_prefixNeighborhood p (k+1)).compl

theorem exteriorRing_subset_prefixNeighborhood (p : Cantor) {n k : ℕ} (h : n≤k) :
    exteriorRing p k⊆prefixNeighborhood p n :=
  fun _ hx j hj => hx.1 j (hj.trans_le h)

theorem exteriorRing_disjoint (p : Cantor) {j k : ℕ} (h : j<k) :
    Disjoint (exteriorRing p j) (exteriorRing p k) :=
  Set.disjoint_left.2 (fun _ hj hk => hj.2 (exteriorRing_subset_prefixNeighborhood p h hk))

theorem mem_exteriorRing_of_near_ne {p q : Cantor} {n : ℕ}
    (hq : q∈prefixNeighborhood p n) (hne : q≠p) :
    ∃ k≥n,q∈exteriorRing p k := by
  classical
  have hDiff : ∃ k,q k≠p k := by
    by_contra h
    exact hne (funext fun k => not_not.1 (fun h' => h ⟨k,h'⟩))
  let k := Nat.find hDiff
  have hK : q k≠p k := Nat.find_spec hDiff
  have hn : n≤k := by
    by_contra! hk
    exact hK (hq k hk)
  refine ⟨k,hn,?_,?_⟩
  · intro j hj
    by_contra h
    exact (Nat.not_le_of_lt hj) (Nat.find_min' hDiff h)
  · exact fun h => hK (h k (Nat.lt_succ_self k))

theorem actual_nonsmall_exterior_window_above {P A K : Set Cantor}
    (hK : IsClosed K) (hPK : P⊆K) (hAP : A⊆P) (hA : ¬ SmallIn P A) :
    ∃ p∈K, p∉P ∧ ∀ n,∃ k≥n,¬ SmallIn P (A∩exteriorRing p k) := by
  obtain ⟨p,hpK,hpP,hCl⟩ := nonSmallCore_has_actual_exterior_cluster hK hPK hAP hA
  refine ⟨p,hpK,hpP,fun n => ?_⟩
  obtain ⟨q,hqNear,hqCore⟩ := mem_closure_iff.1 hCl (prefixNeighborhood p n)
    (isOpen_prefixNeighborhood p n) (fun _ _ => rfl)
  have hNe : q≠p := fun h => hpP (h ▸ hAP hqCore.1)
  obtain ⟨k,hkn,hqW⟩ := mem_exteriorRing_of_near_ne hqNear hNe
  exact ⟨k,hkn,not_small_inter_open_of_mem_nonSmallCore hqCore
    (exteriorRing_isClopen p k).isOpen hqW⟩

def successiveWindowDepth (chooseDepth : ℕ→ℕ) : ℕ→ℕ
  | 0 => chooseDepth 0
  | n+1 => chooseDepth (successiveWindowDepth chooseDepth n+1)

/-- Original pairwise disjoint clopen child windows. Their closures
can accumulate through infinitely many indices only at the same
chosen exterior point, since the n-th window has all first n bits fixed. -/
theorem actual_nonsmall_exterior_windows {P A K : Set Cantor}
    (hK : IsClosed K) (hPK : P⊆K) (hAP : A⊆P) (hA : ¬ SmallIn P A) :
    ∃ p∈K, p∉P ∧ ∃ V : ℕ→Set Cantor,
      (∀ n,IsClopen (V n) ∧ V n⊆prefixNeighborhood p n ∧ ¬ SmallIn P (A∩V n)) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) := by
  classical
  obtain ⟨p,hpK,hpP,hWindows⟩ := actual_nonsmall_exterior_window_above hK hPK hAP hA
  choose d hd hLarge using hWindows
  let k := successiveWindowDepth d
  have hStrict : StrictMono k := strictMono_nat_of_lt_succ (fun n => hd (k n+1))
  have hBound (n : ℕ) : n≤k n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (Nat.succ_le_succ ih).trans (hd (k n+1))
  let V (n : ℕ) := exteriorRing p (k n)
  refine ⟨p,hpK,hpP,V,?_,?_⟩
  · intro n
    refine ⟨exteriorRing_isClopen _ _,exteriorRing_subset_prefixNeighborhood p (hBound n),?_⟩
    cases n with
    | zero => exact hLarge 0
    | succ n => exact hLarge (k n+1)
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact exteriorRing_disjoint p (hStrict h)
    · exact (exteriorRing_disjoint p (hStrict h)).symm

#print axioms actual_nonsmall_exterior_windows

end InvariantsUniversality.Return.CountableSeparation
