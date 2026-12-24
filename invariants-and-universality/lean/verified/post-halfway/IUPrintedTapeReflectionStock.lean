import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Data.Set.Countable

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

variable {A : Type u}

def PrintedTapeStem (C : Set A) := Σ f : Finset ℕ, f→C

instance {C : Set A} [Countable C] : Countable (PrintedTapeStem C) := by
  unfold PrintedTapeStem
  infer_instance

def PrintedTapeStem.cylinder {C : Set A} (w : PrintedTapeStem C) : Set (ℕ→A) :=
  {x | ∀ j : w.1,x j.1=(w.2 j).1}

theorem PrintedTapeStem.cylinder_nonempty {C : Set A} (w : PrintedTapeStem C) (a₀ : A) :
    w.cylinder.Nonempty := by
  refine ⟨fun n=>if h : n∈w.1 then (w.2 ⟨n,h⟩).1 else a₀,?_⟩
  intro j
  simp

variable [TopologicalSpace A] [DiscreteTopology A]

theorem PrintedTapeStem.cylinder_open {C : Set A} (w : PrintedTapeStem C) : IsOpen w.cylinder := by
  have e : w.cylinder = ⋂ j : w.1, (fun x : ℕ→A=>x j.1) ⁻¹' {(w.2 j).1} := by
    ext x
    simp [PrintedTapeStem.cylinder]
  rw [e]
  exact isOpen_iInter_of_finite (fun j=>(isOpen_discrete _).preimage (continuous_apply j.1))

def printedTapeCoe (C : Set A) (x : ℕ→C) : ℕ→A := fun i=>(x i).1

omit [DiscreteTopology A] in
theorem printedTapeCoe_continuous (C : Set A) : Continuous (printedTapeCoe C) :=
  continuous_pi fun i=>continuous_subtype_val.comp (continuous_apply i)

omit [DiscreteTopology A] in
private theorem printedTapes_local_stems
    {C : Set A} {O : Set ((ℕ→C)×(ℕ→C))} (oO : IsOpen O) {x y : ℕ→C}
    (hx : (x,y)∈O) :
    ∃ p q : PrintedTapeStem C,
      printedTapeCoe C x ∈ p.cylinder ∧ printedTapeCoe C y ∈ q.cylinder ∧
      ∀ xv yv : ℕ→C,printedTapeCoe C xv∈p.cylinder→printedTapeCoe C yv∈q.cylinder→(xv,yv)∈O := by
  obtain ⟨U,V,oU,oV,hu,hv,sub⟩ := isOpen_prod_iff.mp oO x y hx
  obtain ⟨f,N,hn,hnU⟩ := isOpen_pi_iff.mp oU x hu
  obtain ⟨g,P,hp,hpV⟩ := isOpen_pi_iff.mp oV y hv
  let p : PrintedTapeStem C := ⟨f,fun i=>x i.1⟩
  let q : PrintedTapeStem C := ⟨g,fun i=>y i.1⟩
  refine ⟨p,q,fun _=>rfl,fun _=>rfl,?_⟩
  intro xv yv hX hY
  apply sub
  refine ⟨hnU ?_,hpV ?_⟩
  · intro i hi
    change xv i∈N i
    have e : xv i=x i := Subtype.ext (hX ⟨i,hi⟩)
    rw [e]
    exact (hn i hi).2
  · intro i hi
    change yv i∈P i
    have e : yv i=y i := Subtype.ext (hY ⟨i,hi⟩)
    rw [e]
    exact (hp i hi).2

omit [TopologicalSpace A] [DiscreteTopology A] in
private theorem printedTape_fill_tuple_later
    (C : ℕ→Set A) (hC : Monotone C) (w : PrintedTapeStem (⋃ n,C n)) :
    ∃ n,∀ i : w.1,(w.2 i).1∈C n := by
  have ind (i : w.1) : ∃ n,(w.2 i).1∈C n := mem_iUnion.mp (w.2 i).2
  choose m hm using ind
  let j := Finset.univ.sup m
  exact ⟨j,fun i=>hC (Finset.le_sup (Finset.mem_univ i)) (hm i)⟩

/-- Reflect a fixed countable bank of ambient dense open tests to a
countable subalphabet, preserving every finitely prescribed cylinder.
In addition the subalphabet is closed under all the indicated finite
operations. No uniform Borel choice of the subalphabet is asserted. -/
theorem printedTape_countable_test_reflection (a₀ : A) (B : Set A) (hB : B.Countable)
    (U : ℕ→Set ((ℕ→A)×(ℕ→A))) (oU : ∀ n,IsOpen (U n)) (dU : ∀ n,Dense (U n))
    (op : ℕ→List A→A) :
    ∃ C : Set A,C.Countable ∧ insert a₀ B⊆C ∧
      (∀ n l, (∀ a∈l,a∈C) → op n l∈C) ∧
      ∀ n,IsOpen ((fun p : (ℕ→C)×(ℕ→C)=>(printedTapeCoe C p.1,printedTapeCoe C p.2)) ⁻¹' U n) ∧
        Dense ((fun p : (ℕ→C)×(ℕ→C)=>(printedTapeCoe C p.1,printedTapeCoe C p.2)) ⁻¹' U n) := by
  have H (D : Set A) (d : ℕ) (p q : PrintedTapeStem D) :
      ∃ z : (ℕ→A)×(ℕ→A),z.1∈p.cylinder ∧ z.2∈q.cylinder ∧ z∈U d := by
    have nz := (p.cylinder_nonempty a₀).prod (q.cylinder_nonempty a₀)
    obtain ⟨z,hz,hU⟩ := (dU d).inter_open_nonempty _ (p.cylinder_open.prod q.cylinder_open) nz
    exact ⟨z,hz.1,hz.2,hU⟩
  choose P hP using H
  let Next (D : Set A) := D ∪
    (⋃ d : ℕ,⋃ p : PrintedTapeStem D,⋃ q : PrintedTapeStem D, 
      range (P D d p q).1 ∪ range (P D d p q).2) ∪
    (⋃ d : ℕ,range (fun l : List D=>op d (l.map Subtype.val)))
  have nextMono (D : Set A) : D⊆Next D := fun _ h=>Or.inl (Or.inl h)
  have nextCount (D : Set A) (hD : D.Countable) : (Next D).Countable := by
    let _ : Countable D := hD.to_subtype
    exact (hD.union (countable_iUnion fun _=>countable_iUnion fun _=>countable_iUnion fun _=>
      (countable_range _).union (countable_range _))).union (countable_iUnion fun _=>countable_range _)
  let C : ℕ→Set A := fun n=>Nat.rec (insert a₀ B) (fun _ D=>Next D) n
  have hC : Monotone C := monotone_nat_of_le_succ (fun n=>nextMono (C n))
  have hc (n : ℕ) : (C n).Countable := by
    induction n with
    | zero => exact hB.insert _
    | succ n ih => exact nextCount _ ih
  let Q := ⋃ n,C n
  have base : insert a₀ B⊆Q := subset_iUnion C 0
  refine ⟨Q,countable_iUnion hc,base,?_,?_⟩
  · intro i l hl
    have Hlist (l : List A) (hl : ∀ a∈l,a∈Q) : ∃ n,∀ a∈l,a∈C n := by
      induction l with
      | nil => exact ⟨0,by simp⟩
      | cons a l ih =>
        obtain ⟨n,hn⟩ := mem_iUnion.mp (hl a (by simp))
        obtain ⟨m,hm⟩ := ih (fun v hv=>hl v (List.mem_cons_of_mem _ hv))
        exact ⟨max n m,fun v hv=>(List.mem_cons.mp hv).elim
          (fun e=>e.symm ▸ hC (le_max_left _ _) hn)
          (fun h=>hC (le_max_right _ _) (hm v h))⟩
    obtain ⟨n,hn⟩ := Hlist l hl
    let L : List ↥(C n) := l.attach.map (fun j=>⟨j.1,hn j.1 j.2⟩)
    have hL : L.map Subtype.val=l := by simp [L,List.map_map,Function.comp_def]
    apply mem_iUnion.mpr
    refine ⟨n+1,Or.inr (mem_iUnion.mpr ⟨i,?_⟩)⟩
    exact ⟨L,congrArg (op i) hL⟩
  · intro j
    have Nop := (oU j).preimage ((printedTapeCoe_continuous Q).prodMap (printedTapeCoe_continuous Q))
    refine ⟨Nop,?_⟩
    rw [dense_iff_inter_open]
    intro V oV nV
    obtain ⟨⟨x,y⟩,hz⟩ := nV
    obtain ⟨p,q,_,_,hsub⟩ := printedTapes_local_stems oV hz
    obtain ⟨n,hn⟩ := printedTape_fill_tuple_later C hC p
    obtain ⟨m,hm⟩ := printedTape_fill_tuple_later C hC q
    let k := max n m
    let p' : PrintedTapeStem (C k) := ⟨p.1,fun i=>⟨(p.2 i).1,hC (le_max_left _ _) (hn i)⟩⟩
    let q' : PrintedTapeStem (C k) := ⟨q.1,fun i=>⟨(q.2 i).1,hC (le_max_right _ _) (hm i)⟩⟩
    let z := P (C k) j p' q'
    have subx (i : ℕ) : z.1 i∈Q :=
      mem_iUnion.mpr ⟨k+1,Or.inl (Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr
        ⟨p',mem_iUnion.mpr ⟨q',Or.inl (mem_range_self i)⟩⟩⟩))⟩
    have suby (i : ℕ) : z.2 i∈Q :=
      mem_iUnion.mpr ⟨k+1,Or.inl (Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr
        ⟨p',mem_iUnion.mpr ⟨q',Or.inr (mem_range_self i)⟩⟩⟩))⟩
    have hz := hP (C k) j p' q'
    let x' : ℕ→Q := fun i=>⟨z.1 i,subx i⟩
    let y' : ℕ→Q := fun i=>⟨z.2 i,suby i⟩
    exact ⟨(x',y'),hsub x' y' hz.1 hz.2.1,hz.2.2⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedTape_countable_test_reflection
