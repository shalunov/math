import IUMarkedExhaustionRKStock

namespace InvariantsUniversality.MarkedFreeze.ExhaustionRoster
open Set Filter Function Topology TopologicalSpace MeasureTheory
open MarkedRoster (Base Row R sameBase)
open JPCube (Cantor)
open scoped Classical
noncomputable section

def gridFlatten (x : MarkedGrid) : Base := fun n=>x (Nat.unpair n).1 (Nat.unpair n).2
theorem gridFlatten_measurable : Measurable gridFlatten := measurable_pi_iff.mpr fun n=>
  (measurable_pi_apply (X:=fun _ : ℕ=>Row) (Nat.unpair n).2).comp
    (measurable_pi_apply (X:=fun _ : ℕ=>Base) (Nat.unpair n).1)

theorem gridFlatten_base (x y : MarkedGrid) :
    sameBase (gridFlatten x) (gridFlatten y) ↔ ∀ p : ℕ×ℕ,R (x p.1 p.2) (y p.1 p.2) := by
  constructor
  · intro h p
    simpa [gridFlatten] using h (Nat.pair p.1 p.2)
  · intro h n
    exact h (Nat.unpair n)

def gridHeads (x : MarkedGrid) : Matrix := fun n k=>
  (x n (Nat.unpair k).1).val 0 (Nat.unpair k).2

theorem gridHeads_measurable : Measurable gridHeads := by
  apply measurable_pi_iff.mpr
  intro n
  apply measurable_pi_iff.mpr
  intro k
  exact (measurable_pi_apply (Nat.unpair k).2).comp ((measurable_pi_apply 0).comp
    (measurable_subtype_coe.comp ((measurable_pi_apply (X:=fun _ : ℕ=>Row) (Nat.unpair k).1).comp
      (measurable_pi_apply (X:=fun _ : ℕ=>Base) n))))

theorem gridHeads_row (x y : MarkedGrid) (n : ℕ) :
    gridHeads x n=gridHeads y n ↔ ∀ j : ℕ,(x n j).val 0=(y n j).val 0 := by
  constructor
  · intro h j
    funext k
    simpa [gridHeads] using congrFun h (Nat.pair j k)
  · intro h
    funext k
    exact congrFun (h (Nat.unpair k).1) (Nat.unpair k).2

theorem gridHeads_eventually (x y : MarkedGrid) :
    EOne (gridHeads x) (gridHeads y) ↔ FiniteRows (gridHeadDisagree x y) := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,fun p hp=>?_⟩
    by_contra! h
    exact hp ((gridHeads_row _ _ _).mp (hn p.1 h) p.2)
  · rintro ⟨n,hn⟩
    refine ⟨n,fun i hi=>(gridHeads_row _ _ _).mpr ?_⟩
    intro j
    by_contra h
    exact (not_lt_of_ge hi) (hn (i,j) h)

theorem markedFiniteRows_to_EOneThree : BorelRed markedFiniteRows EOneThree := by
  obtain ⟨q,mq,_,hq⟩ := MarkedRoster.exists_embedding_base_to_EThree
  refine ⟨fun x=>(gridHeads x,q (gridFlatten x)),gridHeads_measurable.prodMk
    (mq.comp gridFlatten_measurable),fun x y=>?_⟩
  exact and_comm.trans (and_congr (gridHeads_eventually x y).symm
    ((gridFlatten_base x y).symm.trans (hq _ _)))

def evenOddGrid (z : Matrix×Matrix) : MarkedGrid :=
  fun i j=> if i%2=0 then bitRoster (z.1 (i/2) j) else protectedRow (z.2 (i/2))

theorem evenOddGrid_measurable : Measurable evenOddGrid := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : i%2=0
  · have he : (fun z : Matrix×Matrix=>evenOddGrid z i j) =
          fun z=>bitRoster (z.1 (i/2) j) := funext fun _=>ite_eq_left h
    rw [he]
    exact (measurable_of_countable bitRoster).comp ((measurable_pi_apply j).comp
      ((measurable_pi_apply (i/2)).comp measurable_fst))
  · have he : (fun z : Matrix×Matrix=>evenOddGrid z i j) =
          fun z=>protectedRow (z.2 (i/2)) := funext fun _=>ite_eq_right h
    rw [he]
    exact protectedRow_measurable.comp ((measurable_pi_apply (i/2)).comp measurable_snd)

theorem evenOddGrid_base (z w : Matrix×Matrix) :
    (∀ p : ℕ×ℕ,R (evenOddGrid z p.1 p.2) (evenOddGrid w p.1 p.2)) ↔
      CubeTrace.E3 z.2 w.2 := by
  constructor
  · intro h i
    have h' := h (2*i+1,0)
    have he : (2*i+1)%2≠0 := by omega
    have hd : (2*i+1)/2=i := by omega
    exact (protectedRow_exact _ _).mp (by simpa [evenOddGrid,he,hd] using h')
  · intro h p
    by_cases he : p.1%2=0
    · simpa only [evenOddGrid,ite_eq_left he] using bitRoster_R (z.1 (p.1/2) p.2) (w.1 (p.1/2) p.2)
    · simpa only [evenOddGrid,ite_eq_right he] using (protectedRow_exact _ _).mpr (h (p.1/2))

theorem evenOddGrid_heads (z w : Matrix×Matrix) :
    FiniteRows (gridHeadDisagree (evenOddGrid z) (evenOddGrid w)) ↔ EOne z.1 w.1 := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,fun i hi=>funext fun j=>?_⟩
    have he : (2*i)%2=0 := by omega
    have hd : (2*i)/2=i := by omega
    have hx : (2*i,j) ∉ gridHeadDisagree (evenOddGrid z) (evenOddGrid w) :=
      fun h=> (show ¬2*i<n by omega) (hn _ h)
    have hh : ¬ ((bitRoster (z.1 i j)).val 0 ≠ (bitRoster (w.1 i j)).val 0) := by
      simpa only [gridHeadDisagree,mem_ofPred_eq,evenOddGrid,he,ite_eq_left,hd] using hx
    exact (bitRoster_head_eq _ _).mp (Classical.not_not.mp hh)
  · rintro ⟨n,hn⟩
    refine ⟨2*n,fun p hp=>?_⟩
    by_contra! h
    by_cases he : p.1%2=0
    · have hh : z.1 (p.1/2) p.2=w.1 (p.1/2) p.2 := congrFun (hn _ (by omega)) _
      exact hp (by simp only [evenOddGrid,ite_eq_left he,hh])
    · apply hp
      simp only [evenOddGrid,ite_eq_right he]
      exact protectedRow_same_head _ _

theorem eOneThree_to_markedFiniteRows : BorelRed EOneThree markedFiniteRows := by
  refine ⟨evenOddGrid,evenOddGrid_measurable,fun x y=>?_⟩
  exact and_comm.trans (and_congr (evenOddGrid_base x y).symm (evenOddGrid_heads x y).symm)

theorem markedFiniteRows_exact_degree :
    BorelRed markedFiniteRows EOneThree ∧ BorelRed EOneThree markedFiniteRows :=
  ⟨markedFiniteRows_to_EOneThree,eOneThree_to_markedFiniteRows⟩

theorem eOneThree_RK_idealHead (I : BorelNatIdeal) {r : ℕ→ℕ×ℕ} (hr : RKRowMap I r) :
    BorelRed EOneThree (IdealHead I) := eOneThree_to_markedFiniteRows.trans (markedFiniteRows_RK I hr)

end
end InvariantsUniversality.MarkedFreeze.ExhaustionRoster

#print axioms InvariantsUniversality.MarkedFreeze.ExhaustionRoster.markedFiniteRows_exact_degree
#print axioms InvariantsUniversality.MarkedFreeze.ExhaustionRoster.eOneThree_RK_idealHead
