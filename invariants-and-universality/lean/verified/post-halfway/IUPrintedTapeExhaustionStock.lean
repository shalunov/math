import IUPrintedTapeReflectionStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

variable {A : Type u} [TopologicalSpace A] [DiscreteTopology A]

private theorem printedTapeTag_open_dense {C : Set A} (c : C) :
    IsOpen {x : ℕ→C | c∈range x} ∧ Dense {x : ℕ→C | c∈range x} := by
  constructor
  · have e : {x : ℕ→C | c∈range x}=⋃ i : ℕ,(fun x : ℕ→C=>x i) ⁻¹' {c} := by ext x; simp
    rw [e]
    exact isOpen_iUnion fun i=>(isOpen_discrete _).preimage (continuous_apply i)
  · rw [dense_iff_inter_open]
    intro O oO nO
    obtain ⟨x,hx⟩ := nO
    obtain ⟨F,N,hn,hsub⟩ := isOpen_pi_iff.mp oO x hx
    obtain ⟨i,hi⟩ := F.exists_notMem
    let y := Function.update x i c
    refine ⟨y,hsub ?_,⟨i,Function.update_self i c x⟩⟩
    intro j hj
    have ne : j≠i := fun e=>hi (e ▸ (show j∈F from hj))
    simpa only [y,Function.update_of_ne ne] using (hn j hj).2

/-- After reflection, the two actual tapes can each enumerate the
whole countable alphabet and satisfy every reflected test together. -/
theorem printedTapes_exhaust_reflected (C : Set A) (hc : C.Countable) (ne : C.Nonempty)
    (U : ℕ→Set ((ℕ→A)×(ℕ→A)))
    (tests : ∀ n,IsOpen ((fun p : (ℕ→C)×(ℕ→C)=>(printedTapeCoe C p.1,printedTapeCoe C p.2)) ⁻¹' U n) ∧
      Dense ((fun p : (ℕ→C)×(ℕ→C)=>(printedTapeCoe C p.1,printedTapeCoe C p.2)) ⁻¹' U n)) :
    ∃ x y : ℕ→A,range x=C ∧ range y=C ∧ ∀ n,(x,y)∈U n := by
  let _ : Countable C := hc.to_subtype
  let _ : Nonempty C := ne.to_subtype
  let T (t : ℕ⊕(Bool×C)) : Set ((ℕ→C)×(ℕ→C)) := match t with
    | .inl n => (fun p=>(printedTapeCoe C p.1,printedTapeCoe C p.2)) ⁻¹' U n
    | .inr (false,c) => {x | c∈range x}×ˢuniv
    | .inr (true,c) => univ×ˢ{x | c∈range x}
  have h (t : ℕ⊕(Bool×C)) : IsOpen (T t) ∧ Dense (T t) := by
    rcases t with n|⟨b,c⟩
    · exact tests n
    · obtain ⟨ho,hd⟩ := printedTapeTag_open_dense c
      cases b
      · exact ⟨ho.prod isOpen_univ,hd.prod dense_univ⟩
      · exact ⟨isOpen_univ.prod ho,dense_univ.prod hd⟩
  obtain ⟨⟨x,y⟩,hxy⟩ := (dense_iInter_of_isOpen (fun t=>(h t).1) (fun t=>(h t).2)).nonempty
  have hAll := mem_iInter.mp hxy
  refine ⟨printedTapeCoe C x,printedTapeCoe C y,?_ ,?_,fun n=>hAll (.inl n)⟩
  · refine Subset.antisymm (by rintro _ ⟨i,rfl⟩; exact (x i).2) (fun a ha=>?_)
    obtain ⟨i,hi⟩ := (show ⟨a,ha⟩∈range x from (hAll (.inr (false,⟨a,ha⟩))).1)
    exact ⟨i,congrArg Subtype.val hi⟩
  · refine Subset.antisymm (by rintro _ ⟨i,rfl⟩; exact (y i).2) (fun a ha=>?_)
    obtain ⟨i,hi⟩ := (show ⟨a,ha⟩∈range y from (hAll (.inr (true,⟨a,ha⟩))).2)
    exact ⟨i,congrArg Subtype.val hi⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedTapes_exhaust_reflected
