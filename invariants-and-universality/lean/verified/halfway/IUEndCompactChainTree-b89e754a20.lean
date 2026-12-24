import IUEndCompactPairTree

open Set Function Filter Ordinal Topology
open scoped Classical Topology
namespace InvariantsUniversality.Chapter18
noncomputable section
universe u

def endCompactExtend (t : EndCompactNode) (n : ℕ) : EndCompactLetter :=
  t[n]?.getD (false,false)

theorem endCompactExtend_get (t : EndCompactNode) (k : ℕ) (h : k<t.length) :
    endCompactExtend t k=t[k] := by simp [endCompactExtend,List.getElem?_eq_getElem h]

theorem endCompactExtend_word_full (t : EndCompactNode) :
    endCompactWord (endCompactExtend t) t.length=t := by
  apply List.ext_getElem
  · exact endCompactWord_length _ _
  · intro k hk hk'
    rw [endCompactWord_get,endCompactExtend_get]

private theorem endCompact_finite_nodes_at_depth (r : ℕ) :
    {t : EndCompactNode | t.length≤r}.Finite := by
  let s (n : ℕ) := Set.range (List.ofFn : (Fin n→EndCompactLetter)→EndCompactNode)
  have all : (⋃ n∈(Iic r : Set ℕ),s n).Finite :=
    (Set.finite_Iic r).biUnion (fun _ _=>Set.finite_range _)
  apply all.subset
  intro t ht
  exact mem_iUnion.2 ⟨t.length,mem_iUnion.2 ⟨ht,
    ⟨fun k=>endCompactExtend t k.val,endCompactExtend_word_full t⟩⟩⟩

/-- The two-color infinite chain-or-antichain conclusion for the
actual finite-alphabet tree, proved from accumulation of extensions. -/
theorem endCompact_chain_or_antichain {V : Set EndCompactNode} (hv : V.Infinite) :
    (∃ p,(V∩endCompactBranchNodes p).Infinite) ∨
      ∃ A : Set EndCompactNode,A⊆V ∧ A.Infinite ∧ EndCompactAntichain A := by
  classical
  let f (n : ℕ) := (Set.Infinite.natEmbedding V hv n).val
  have fi : Injective f := Subtype.val_injective.comp (Set.Infinite.natEmbedding V hv).injective
  obtain ⟨p,i,hi,c⟩ := CompactSpace.tendsto_subseq (fun n=>endCompactExtend (f n))
  let t (n : ℕ) := f (i n)
  have ti : Injective t := fi.comp hi.injective
  by_cases done : (V∩endCompactBranchNodes p).Infinite
  · exact Or.inl ⟨p,done⟩
  apply Or.inr
  have tV (n : ℕ) : t n∈V := (Set.Infinite.natEmbedding V hv (i n)).property
  have step (d : ℕ) : ∃ w∈V,(∀ k<d,k<w.length ∧ endCompactExtend w k=p k) ∧
      ∃ k<w.length,endCompactExtend w k≠p k := by
    have avoid := (Set.Finite.preimage ti.injOn (Set.not_infinite.1 done)).eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at avoid
    have len := (Set.Finite.preimage ti.injOn (endCompact_finite_nodes_at_depth d)).eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at len
    have event (j : Fin d) : ∀ᶠ n in atTop,endCompactExtend (t n) j.val=p j.val := by
      have cj := (tendsto_pi_nhds.1 c) j.val
      rw [nhds_discrete EndCompactLetter] at cj
      exact tendsto_pure.1 cj
    obtain ⟨n,na,nl,eq⟩ := (avoid.and (len.and (eventually_all.2 event))).exists
    have ln : d<(t n).length := lt_of_not_ge nl
    refine ⟨t n,tV n,fun j hj=>⟨hj.trans ln,eq ⟨j,hj⟩⟩,?_⟩
    by_contra! h
    apply na
    refine ⟨tV n,(t n).length,?_⟩
    exact ((endCompactWord_prefix_of_eq (p:=endCompactExtend (t n)) (q:=p) h).symm).trans
      (endCompactExtend_word_full _)
  choose w wV same diff using step
  choose k klen kne using diff
  let d : ℕ→ℕ := Nat.rec 0 (fun _ v=>k v+1)
  have guard (n : ℕ) : d n≤k (d n) := by
    by_contra! h
    exact kne (d n) (same (d n) (k (d n)) h).2
  have di : StrictMono d := strictMono_nat_of_lt_succ (fun n=>Nat.lt_succ_of_le (guard n))
  let a (n : ℕ) := w (d n)
  have apart (n m : ℕ) (h : n<m) :
      ¬a n <+: a m ∧ ¬a m <+: a n := by
    have klt : k (d n)<d m := (Nat.lt_succ_self _).trans_le (di.monotone (Nat.succ_le_of_lt h))
    have ln : k (d n)<(a n).length := klen (d n)
    have lm : k (d n)<(a m).length := (same (d m) _ klt).1
    have en : endCompactExtend (a n) (k (d n))≠p (k (d n)) := kne (d n)
    have em : endCompactExtend (a m) (k (d n))=p (k (d n)) := (same (d m) _ klt).2
    rw [endCompactExtend_get _ _ ln] at en
    rw [endCompactExtend_get _ _ lm] at em
    exact ⟨fun pr=>en ((pr.getElem ln).trans em),fun pr=>en ((pr.getElem lm).symm.trans em)⟩
  have ai : Injective a := by
    intro n m h
    rcases lt_trichotomy n m with lt|eq|gt
    · exact False.elim ((apart n m lt).1 (h ▸ List.prefix_rfl))
    · exact eq
    · exact False.elim ((apart m n gt).1 (h.symm ▸ List.prefix_rfl))
  refine ⟨range a,range_subset_iff.2 (fun n=>wV (d n)),infinite_range_of_injective ai,?_⟩
  rintro _ _ ⟨n,rfl⟩ ⟨m,rfl⟩ h
  rcases lt_trichotomy n m with lt|eq|gt
  · exact False.elim ((apart n m lt).1 h)
  · rw [eq]
  · exact False.elim ((apart m n gt).2 h)

theorem endCompact_branches_inf_inter_eq {p q : EndCompactBranch}
    (hi : (endCompactBranchNodes p∩endCompactBranchNodes q).Infinite) : p=q := by
  funext k
  have ex : ∃ t∈endCompactBranchNodes p∩endCompactBranchNodes q,k<t.length := by
    by_contra! h
    exact hi ((endCompact_finite_nodes_at_depth k).subset h)
  obtain ⟨t,⟨hp,hq⟩,kt⟩ := ex
  have a := endCompactWord_eq_of_mem hp
  have b := endCompactWord_eq_of_mem hq
  have e := List.getElem_of_eq (a.trans b.symm) (show k<(endCompactWord p t.length).length by
    simpa only [endCompactWord_length] using kt)
  rwa [endCompactWord_get,endCompactWord_get] at e

theorem endCompact_request_inf_iff (x : ℕ→Bool) (p : EndCompactBranch) :
    (endCompactReadBank (endCompactRectangleRequest x)∩endCompactBranchNodes p).Infinite ↔
      (fun k=>(p k).1)=x := by
  constructor
  · intro h
    funext k
    have ex : ∃ t∈endCompactReadBank (endCompactRectangleRequest x)∩endCompactBranchNodes p,k<t.length := by
      by_contra! hh
      exact h ((endCompact_finite_nodes_at_depth k).subset hh)
    obtain ⟨t,⟨ht,hp⟩,kt⟩ := ex
    rw [← endCompactWord_eq_of_mem hp] at ht
    exact (endCompact_prefix_in_request_iff x p t.length).1 ht k kt
  · intro h
    have all : endCompactBranchNodes p⊆
        endCompactReadBank (endCompactRectangleRequest x)∩endCompactBranchNodes p := by
      rintro _ ⟨n,rfl⟩
      exact ⟨(endCompact_prefix_in_request_iff x p n).2 (fun k _=>congrFun h k),mem_range_self n⟩
    apply Set.Infinite.mono all
    apply infinite_range_of_injective
    intro n m e
    simpa only [endCompactWord_length] using congrArg List.length e

#print axioms endCompact_chain_or_antichain
#print axioms endCompact_request_inf_iff
end
end InvariantsUniversality.Chapter18
