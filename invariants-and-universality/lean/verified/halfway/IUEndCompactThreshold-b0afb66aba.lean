import IUEndCompactBankWitness
import IUEndCompactChainTree

open Set Function Ordinal Order Topology
open scoped Classical Topology
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter1
noncomputable section
universe u

def EndCompactLiveBranches (Q : Set (EndCompactBranch×(ℕ→ℕ))) : Set EndCompactBranch :=
  {p | ¬∃ z,(p,z)∈Q}

def EndCompactAdmissible (a ell : Ordinal.{u}) (A : Set EndCompactBankSpace)
    (j : EndCompactNode→Ordinal.{u}) : Prop :=
  (∀ t,j t≤a) ∧ ∀ U∈A,cut j (endCompactReadBank U)<ell

def endCompactWordVector (r : ℕ→Ordinal.{u}) (p : EndCompactBranch) (t : EndCompactNode) : Ordinal.{u} :=
  if t∈endCompactBranchNodes p then r t.length else 0

theorem endCompactWordVector_lt {ell : Ordinal.{u}} (h : 0<ell) (r : ℕ→Ordinal.{u})
    (cap : ∀ n,r n<ell) (p : EndCompactBranch) (t : EndCompactNode) :
    endCompactWordVector r p t<ell := by
  unfold endCompactWordVector
  split
  · exact cap _
  · exact h

private theorem endCompact_cut_finiteBranch {ell : Ordinal.{u}} (h : 0<ell) (r : ℕ→Ordinal.{u})
    (cap : ∀ n,r n<ell) (p : EndCompactBranch) (A : Set EndCompactNode)
    (f : (A∩endCompactBranchNodes p).Finite) :
    cut (endCompactWordVector r p) A<ell := by
  let v := endCompactWordVector r p
  have less := endCompactWordVector_lt h r cap p
  have bd (z : Ordinal.{u}) := cut_le_iff (fun t=>(less t).le) A (b:=z)
  by_cases ne : (A∩endCompactBranchNodes p).Nonempty
  · let _ : Finite ↑(A∩endCompactBranchNodes p) := f.to_subtype
    let _ : Nonempty ↑(A∩endCompactBranchNodes p) := ne.to_subtype
    obtain ⟨t,ht⟩ := Finite.exists_max (fun t : ↥(A∩endCompactBranchNodes p)=>v t.val)
    have le : cut v A≤v t.val := (bd _).2 fun b hb=>by
      by_cases hp : b∈endCompactBranchNodes p
      · exact ht ⟨b,hb,hp⟩
      · simp only [v,endCompactWordVector,ite_eq_right hp,zero_le]
    exact le.trans_lt (less _)
  · apply lt_of_le_of_lt ((bd 0).2 ?_) h
    intro t ht
    have no : ¬t∈endCompactBranchNodes p := fun hp=>ne ⟨t,ht,hp⟩
    simp only [endCompactWordVector,ite_eq_right no,le_rfl]

private theorem endCompact_cut_infiniteBranch {ell : Ordinal.{u}} (h : 0<ell) (r : ℕ→Ordinal.{u})
    (cap : ∀ n,r n<ell) (mono : Monotone r) (cof : ∀ b<ell,∃ n,b<r n)
    (p : EndCompactBranch) (U : Set EndCompactNode) (inf : (U∩endCompactBranchNodes p).Infinite) :
    cut (endCompactWordVector r p) U=ell := by
  let v := endCompactWordVector r p
  have bd : ∀ t,v t≤ell := fun t=>(endCompactWordVector_lt h r cap p t).le
  apply (cut_le_height bd U).antisymm
  apply le_of_not_gt
  intro less
  obtain ⟨n,hn⟩ := cof _ less
  have ex : ∃ m≥n,endCompactWord p m ∈ U := by
    by_contra! bad
    apply inf
    apply (finite_range (fun m : Fin n=>endCompactWord p m.val)).subset
    rintro t ⟨ht,⟨m,rfl⟩⟩
    exact ⟨⟨m,lt_of_not_ge (fun hm=>bad m hm ht)⟩,rfl⟩
  obtain ⟨m,hm,hu⟩ := ex
  have t := le_cut bd hu
  have eq : v (endCompactWord p m)=r m := by
    unfold v endCompactWordVector
    rw [ite_eq_left (show endCompactWord p m∈endCompactBranchNodes p from mem_range_self m),
      endCompactWord_length]
  rw [eq] at t
  exact hn.not_ge ((mono hm).trans t)

private theorem endCompact_antichain_finite_onBranch {A : Set EndCompactNode}
    (hA : EndCompactAntichain A) (p : EndCompactBranch) :
    (A∩endCompactBranchNodes p).Finite := by
  by_cases ne : (A∩endCompactBranchNodes p).Nonempty
  · obtain ⟨t,ht,⟨n,rfl⟩⟩ := ne
    apply (finite_singleton (endCompactWord p n)).subset
    rintro _ ⟨hs,⟨m,rfl⟩⟩
    rcases le_total m n with le|le
    · exact hA hs ht (endCompactWord_prefix le)
    · exact (hA ht hs (endCompactWord_prefix le)).symm
  · rw [Set.not_nonempty_iff_eq_empty.1 ne]
    exact Set.finite_empty

theorem endCompact_live_vector_admissible
    {Q : Set (EndCompactBranch×(ℕ→ℕ))} (hQ : IsClosed Q)
    {a ell : Ordinal.{u}} (aell : ell≤a) (pos : 0<ell) (r : ℕ→Ordinal.{u})
    (hr : ∀ n,r n<ell) {p : EndCompactBranch} (hp : p∈EndCompactLiveBranches Q) :
    EndCompactAdmissible a ell (endCompactFullBank Q) (endCompactWordVector r p) := by
  refine ⟨fun t=>(endCompactWordVector_lt pos r hr p t).le.trans aell,fun U hU=>?_⟩
  apply endCompact_cut_finiteBranch pos r hr p _
  rcases hU with h|h
  · by_contra! inf
    obtain ⟨q,z,hq,incl⟩ := endCompact_thinned_infinite_witness hQ h (inf.mono inter_subset_left)
    have eq : p=q := endCompact_branches_inf_inter_eq
      (inf.mono (fun _ hx=>⟨hx.2,incl hx.1⟩))
    exact hp ⟨z,eq.symm ▸ hq⟩
  · exact endCompact_antichain_finite_onBranch h p

theorem endCompact_admissible_singleton_strict
    {Q : Set (EndCompactBranch×(ℕ→ℕ))} {a ell : Ordinal.{u}} {j : EndCompactNode→Ordinal.{u}}
    (hj : EndCompactAdmissible a ell (endCompactFullBank Q) j) (t : EndCompactNode) : j t<ell := by
  let u : EndCompactBankSpace := fun w=>decide (w=t)
  have eq : endCompactReadBank u={t} := by ext; simp [endCompactReadBank,u]
  have A : EndCompactAntichain (endCompactReadBank u) := by
    rw [eq]
    intro x y hx hy _
    exact (mem_singleton_iff.1 hx).trans (mem_singleton_iff.1 hy).symm
  exact (le_cut hj.1 (show t∈endCompactReadBank u by simp [eq])).trans_lt (hj.2 u (Or.inr A))

/-- Exact branch criterion for survival of the first ordinal block.
No completeness assumption and no regularity of the observed subset. -/
theorem endCompact_bank_threshold
    {Q : Set (EndCompactBranch×(ℕ→ℕ))} (hQ : IsClosed Q)
    {a ell : Ordinal.{u}} (aell : ell≤a) (pos : 0<ell) (r : ℕ→Ordinal.{u})
    (hr : ∀ n,r n<ell) (mono : Monotone r) (cof : ∀ b<ell,∃ n,b<r n)
    (U : Set EndCompactNode) :
    (∃ j,EndCompactAdmissible a ell (endCompactFullBank Q) j ∧ ell≤cut j U) ↔
      ∃ p∈EndCompactLiveBranches Q,(U∩endCompactBranchNodes p).Infinite := by
  classical
  constructor
  · rintro ⟨j,hj,high⟩
    have sl := endCompact_admissible_singleton_strict hj
    have each (b : Iio ell) : ∃ t∈U,b.val<j t := by
      by_contra! h
      exact b.property.not_ge (high.trans ((cut_le_iff hj.1 U).2 h))
    choose f fU fhi using each
    let d : ℕ→Iio ell := Nat.rec ⟨r 0,hr 0⟩
      (fun n b=>⟨max (r (n+1)) (j (f b)),max_lt (hr _) (sl _)⟩)
    let t (n : ℕ) := f (d n)
    have rt (n : ℕ) : r n<j (t n) := by
      apply lt_of_le_of_lt _ (fhi (d n))
      cases n with
      | zero => exact le_rfl
      | succ n => exact le_max_left _ _
    have st : StrictMono (j∘t) := strictMono_nat_of_lt_succ (fun n=>
      (le_max_right (r (n+1)) (j (f (d n)))).trans_lt (fhi (d (n+1))))
    have ti : Injective t := fun n m e=>st.injective (congrArg j e)
    have subHigh {A : Set EndCompactNode} (Ai : A.Infinite) (incl : A⊆range t) :
        ell≤cut j A := by
      apply le_of_not_gt
      intro h
      obtain ⟨n,hn⟩ := cof _ h
      have ex : ∃ m≥n,t m ∈ A := by
        by_contra! bad
        apply Ai
        apply (finite_range (fun m : Fin n=>t m.val)).subset
        intro k hk
        obtain ⟨m,rfl⟩ := incl hk
        exact ⟨⟨m,lt_of_not_ge (fun hm=>bad m hm hk)⟩,rfl⟩
      obtain ⟨m,hm,mt⟩ := ex
      exact ((hn.trans_le (mono hm)).trans (rt m)).not_ge (le_cut hj.1 mt)
    rcases endCompact_chain_or_antichain (infinite_range_of_injective ti) with ⟨p,hp⟩|⟨A,incl,Ai,ant⟩
    · refine ⟨p,?_,hp.mono (inter_subset_inter (range_subset_iff.2 (fun n=>fU (d n))) (by rfl))⟩
      rintro ⟨z,q⟩
      obtain ⟨u,uu,ui,sub⟩ := endCompact_thin_infinite_branch q hp inter_subset_right
      exact (hj.2 u (Or.inl uu)).not_ge (subHigh ui (sub.trans inter_subset_left))
    · let u : EndCompactBankSpace := fun t=>decide (t∈A)
      have eq : endCompactReadBank u=A := by ext; simp [endCompactReadBank,u]
      have ae : EndCompactAntichain (endCompactReadBank u) := eq.symm ▸ ant
      have test := hj.2 u (Or.inr ae)
      rw [eq] at test
      exact False.elim (test.not_ge (subHigh Ai incl))
  · rintro ⟨p,hp,hi⟩
    exact ⟨endCompactWordVector r p,endCompact_live_vector_admissible hQ aell pos r hr hp,
      (endCompact_cut_infiniteBranch pos r hr mono cof p U hi).ge⟩

#print axioms endCompact_bank_threshold
end
end InvariantsUniversality.Chapter18
