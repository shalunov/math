import IUCompactFibreHeap

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.CountableNovikov
open PrimeExtension PrimeChain

/-- Finite tests pin one actual parameter in the compact input. The
closures here are in the parameter, not in the product Borel graph. -/
theorem FullFibreHeap.common_parameter
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {f g : BaireTape→X×Cantor}
    {V : ℕ→Set BaireTape} (H : FullFibreHeap f g V) :
    ∃ x : X,∀ i,
      x∈closure ((Prod.fst∘f) '' (H.nodes i).pos f) ∧
      x∈closure ((Prod.fst∘g) '' (H.nodes i).neg g) := by
  let A (i : ℕ) := closure ((Prod.fst∘f) '' (H.nodes i).pos f) ∩
    closure ((Prod.fst∘g) '' (H.nodes i).neg g)
  let B (N : ℕ) := ⋂ (i : ℕ) (_ : i ≤ N),A i
  have cl (n : ℕ) : IsClosed (B n) := isClosed_iInter (fun _=>
    isClosed_iInter (fun _=>isClosed_closure.inter isClosed_closure))
  have sub (n : ℕ) : B (n+1)⊆B n := by
    intro x hx
    exact mem_iInter.mpr (fun i=>mem_iInter.mpr (fun hi=>mem_iInter.mp (mem_iInter.mp hx i) (by omega)))
  have ne (N : ℕ) : (B N).Nonempty := by
    let a : CountableRank := ⟨0,Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩
    obtain ⟨x,hx⟩ := H.compatibility a N
    refine ⟨x,mem_iInter.mpr (fun i=>mem_iInter.mpr (fun hi=>?_))⟩
    obtain ⟨q,hq,e,h⟩ := hx i hi
    obtain ⟨_,_,y,hy,he⟩ := mem_closure_iff.mp h Set.univ isOpen_univ (mem_univ _)
    exact ⟨subset_closure ⟨y,hy.2,congrArg Prod.fst he⟩,subset_closure ⟨q,hq,e⟩⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B sub ne
    (cl 0).isCompact cl
  exact ⟨x,fun i=>mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx i) i) le_rfl⟩

def fibreHeapAddress (b : Cantor) : ℕ→ℕ
  | 0=>0
  | n+1=>2*fibreHeapAddress b n+(if b n then 2 else 1)

theorem fibreHeapAddress_depth (b : Cantor) (n : ℕ) : n≤fibreHeapAddress b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fibreHeapAddress]
    split <;> omega

theorem fibreHeapAddress_agreement {b b' : Cantor} {n : ℕ}
    (h : ∀ i<n,b i=b' i) : fibreHeapAddress b n=fibreHeapAddress b' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fibreHeapAddress,fibreHeapAddress,h n (by omega),ih (fun i hi=>h i (by omega))]

namespace FullFibreHeap
variable {X : Type*} {f g : BaireTape→X×Cantor} {V : ℕ→Set BaireTape}

def branch (H : FullFibreHeap f g V) (b : Cantor) (n : ℕ) : FibreSplitChart :=
  H.nodes (fibreHeapAddress b n)

theorem branch_output_subset (H : FullFibreHeap f g V) (b : Cantor) (n : ℕ) :
    cubeCell (H.branch b (n+1)).output⊆cubeCell (H.branch b n).output := by
  unfold branch
  rw [fibreHeapAddress]
  split
  · exact (H.splitting _).2.1
  · exact (H.splitting _).1

theorem branch_output_width (H : FullFibreHeap f g V) (b : Cantor) (n : ℕ) :
    n≤(H.branch b n).output.1 := by
  cases n with
  | zero => omega
  | succ n =>
    apply (Nat.succ_le_succ (fibreHeapAddress_depth b n)).trans
    unfold branch
    rw [fibreHeapAddress]
    split
    · exact (H.splitting _).2.2.2.2.2.2.2.1
    · exact (H.splitting _).2.2.2.2.2.2.1

theorem exists_branch_output (H : FullFibreHeap f g V) (b : Cantor) :
    ∃ y : Cantor,∀ n,y∈cubeCell (H.branch b n).output := by
  let A (n : ℕ) := cubeCell (H.branch b n).output
  have cl (n : ℕ) : IsClosed (A n) := cubeCell_closed _
  have ne (n : ℕ) : (A n).Nonempty := by
    let c := (H.branch b n).output
    refine ⟨BitRealizer.prefixCenter c.1 c.2,?_⟩
    change wordRead c.1 (BitRealizer.prefixCenter c.1 c.2)=c.2
    funext i
    simp [wordRead,BitRealizer.prefixCenter,i.isLt]
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    (H.branch_output_subset b) ne (cl 0).isCompact cl
  exact ⟨y,mem_iInter.mp hy⟩

noncomputable def read (H : FullFibreHeap f g V) (b : Cantor) : Cantor :=
  (H.exists_branch_output b).choose

theorem read_mem (H : FullFibreHeap f g V) (b : Cantor) (n : ℕ) :
    H.read b∈cubeCell (H.branch b n).output := (H.exists_branch_output b).choose_spec n

theorem read_prefix (H : FullFibreHeap f g V) (b : Cantor) (n : ℕ)
    {y : Cantor} (hy : y∈cubeCell (H.branch b n).output) :
    y∈PiNat.cylinder (H.read b) n := by
  have hy' := H.read_mem b n
  let c := (H.branch b n).output
  change wordRead c.1 y=c.2 at hy
  change wordRead c.1 (H.read b)=c.2 at hy'
  exact PiNat.mem_cylinder_iff.mpr (fun i hi=>congrFun (hy.trans hy'.symm)
    ⟨i,hi.trans_le (H.branch_output_width b n)⟩)

theorem read_continuous (H : FullFibreHeap f g V) : Continuous H.read := by
  rw [continuous_def]
  intro U oU
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  have hh : H.read b∈U := hb
  obtain ⟨_,⟨y,n,rfl⟩,hy,sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ=>Bool)).exists_subset_of_mem_open hh oU
  have eq := PiNat.mem_cylinder_iff_eq.mp hy
  apply Filter.mem_of_superset ((PiNat.isOpen_cylinder (fun _ : ℕ=>Bool) b n).mem_nhds
    (PiNat.mem_cylinder_iff_eq.mpr rfl))
  intro b' hb'
  apply sub
  rw [← eq]
  apply H.read_prefix b n
  have e := fibreHeapAddress_agreement (fun i hi=>(PiNat.mem_cylinder_iff.mp hb' i hi).symm)
  simpa only [branch,← e] using H.read_mem b' n

end FullFibreHeap
end InvariantsUniversality.CountableNovikov
