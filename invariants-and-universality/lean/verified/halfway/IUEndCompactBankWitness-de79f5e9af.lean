import IUEndCompactBankCarrier

open Set Function Filter Topology
open scoped Classical Topology
namespace InvariantsUniversality.Chapter18
noncomputable section

private theorem endCompact_atMostOneMarker_closed :
    IsClosed {q : EndCompactBranch×EndCompactWitness |
      ∀ k i j,q.2 k i=true→q.2 k j=true→i=j} := by
  have e : {q : EndCompactBranch×EndCompactWitness |
      ∀ k i j,q.2 k i=true→q.2 k j=true→i=j} =
      ⋂ (k : ℕ) (i : ℕ) (j : ℕ), if i=j then Set.univ else
        {q : EndCompactBranch×EndCompactWitness | q.2 k i=false} ∪
        {q : EndCompactBranch×EndCompactWitness | q.2 k j=false} := by
    ext q
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h k i j
      split
      · exact mem_univ _
      · rename_i hn
        by_cases hi : q.2 k i=true
        · exact Or.inr (Bool.eq_false_of_not_eq_true (fun hj=>hn (h k i j hi hj)))
        · exact Or.inl (Bool.eq_false_of_not_eq_true hi)
    · intro h k i j hi hj
      by_contra ne
      have t := h k i j
      rw [ite_eq_right ne] at t
      rcases t with ti|tj
      · have b : true=false := hi.symm.trans ti; cases b
      · have b : true=false := hj.symm.trans tj; cases b
  rw [e]
  refine isClosed_iInter fun k=>isClosed_iInter fun i=>isClosed_iInter fun j=>?_
  split
  · exact isClosed_univ
  · have fi : Continuous (fun p : EndCompactBranch×EndCompactWitness=>p.2 k i) :=
      (continuous_apply i).comp ((continuous_apply k).comp continuous_snd)
    have fj : Continuous (fun p : EndCompactBranch×EndCompactWitness=>p.2 k j) :=
      (continuous_apply j).comp ((continuous_apply k).comp continuous_snd)
    exact ((isClosed_singleton (x:=false)).preimage fi).union ((isClosed_singleton (x:=false)).preimage fj)

theorem endCompact_thinned_infinite_witness
    {Q : Set (EndCompactBranch×(ℕ→ℕ))} (hQ : IsClosed Q)
    {u : EndCompactBankSpace} (hu : u∈endCompactThinnedBank Q) (hi : (endCompactReadBank u).Infinite) :
    ∃ p z,(p,z)∈Q ∧ endCompactReadBank u⊆endCompactBranchNodes p := by
  obtain ⟨⟨p,w,u'⟩,hh,rfl⟩ := hu
  rcases hh with ⟨cl,hOn,cap⟩
  have uniq : ∀ k i j,w k i=true→w k j=true→i=j := by
    apply (closure_minimal ?_ endCompact_atMostOneMarker_closed) cl
    rintro _ ⟨⟨p,z⟩,_,rfl⟩ k i j hi hj
    exact ((endCompactSpike_truth _ _).1 hi).trans ((endCompactSpike_truth _ _).1 hj).symm
  have someMarker (k : ℕ) : ∃ l,w k l=true := by
    let e : Fin (k+1) ↪ EndCompactNode :=
      Fin.valEmbedding.trans ((Set.Infinite.natEmbedding (endCompactReadBank u') hi).trans (Function.Embedding.subtype _))
    let r := Finset.univ.sup (fun i=>(e i).length)
    have ok (i : Fin (k+1)) : (e i).length≤r ∧ u' (e i)=true :=
      ⟨Finset.le_sup (f:=fun i=>(e i).length) (Finset.mem_univ i),
        (Set.Infinite.natEmbedding (endCompactReadBank u') hi i.val).property⟩
    obtain ⟨l,hl⟩ := cap k r e ok
    exact ⟨l.val,hl⟩
  choose z hz using someMarker
  have we : (fun k=>endCompactSpike (z k))=w := by
    funext k i
    cases e : w k i with
    | false =>
      have ne : i≠z k := fun h=>by subst i; exact Bool.noConfusion ((hz k).symm.trans e)
      exact Bool.eq_false_of_not_eq_true (fun hi=>ne ((endCompactSpike_truth _ _).1 hi))
    | true => exact (endCompactSpike_truth _ _).2 (uniq _ _ _ e (hz k))
  have wz : endCompactAugment (p,z)=(p,w) := congrArg (fun e=>(p,e)) we
  have real : (p,z)∈Q := by
    rw [← hQ.closure_eq,endCompactAugment_embedding.closure_eq_preimage_closure_image]
    change endCompactAugment (p,z)∈closure (endCompactAugment '' Q)
    rw [wz]
    exact cl
  exact ⟨p,z,real,fun t ht=>⟨t.length,hOn t ht⟩⟩

theorem endCompact_thin_infinite_branch
    {Q : Set (EndCompactBranch×(ℕ→ℕ))} {p : EndCompactBranch} {z : ℕ→ℕ}
    (hpz : (p,z)∈Q) {A : Set EndCompactNode} (inf : A.Infinite) (branch : A⊆endCompactBranchNodes p) :
    ∃ u∈endCompactThinnedBank Q,(endCompactReadBank u).Infinite ∧ endCompactReadBank u⊆A := by
  have later (b : ℕ) : ∃ n,b<n ∧ endCompactWord p n∈A := by
    by_contra! h
    apply inf
    have f : (endCompactWord p '' (Iic b : Set ℕ)).Finite := (Set.finite_Iic b).image _
    refine f.subset (fun t ht=>?_ )
    obtain ⟨n,rfl⟩ := branch ht
    exact ⟨n,le_of_not_gt (fun lt=>h n lt ht),rfl⟩
  choose n hn keep using later
  let d : ℕ→ℕ := Nat.rec (n (z 0)) (fun k x=>n (max x (z (k+1))))
  have di : StrictMono d :=
    strictMono_nat_of_lt_succ (fun k=>(le_max_left _ _).trans_lt (hn _))
  have big (k : ℕ) : z k≤d k := by
    cases k with
    | zero => exact (hn _).le
    | succ k => exact (le_max_right _ _).trans (hn _).le
  have stay (k : ℕ) : endCompactWord p (d k)∈A := by
    cases k with
    | zero => exact keep _
    | succ k => exact keep _
  let V := Set.range (fun k=>endCompactWord p (d k))
  let u : EndCompactBankSpace := fun t=>decide (t∈V)
  have uv : endCompactReadBank u=V := by ext; simp [endCompactReadBank,u]
  have vi : Injective (fun k=>endCompactWord p (d k)) := fun x y eq=>
    di.injective (by simpa only [endCompactWord_length] using congrArg List.length eq)
  have hOn : EndCompactNodeIsOn p u := by
    intro t ht
    exact endCompactWord_eq_of_mem (by
      have h : t∈endCompactReadBank u := ht
      rw [uv] at h
      obtain ⟨j,rfl⟩ := h
      exact mem_range_self _)
  have cap : EndCompactDepthCap (fun k=>endCompactSpike (z k)) u := by
    intro k r s hs
    have pick (i : Fin (k+1)) : ∃ j,endCompactWord p (d j)=s i := by
      change s i∈V
      rw [← uv]
      exact (hs i).2
    choose j hj using pick
    have ok : z k≤r := by
      by_contra! bad
      have before (i : Fin (k+1)) : j i<k := by
        by_contra! le
        have sl := (hs i).1
        rw [← hj i,endCompactWord_length] at sl
        exact bad.not_ge ((big k).trans ((di.monotone le).trans sl))
      let f (i : Fin (k+1)) : Fin k := ⟨j i,before i⟩
      have fi : Injective f := by
        intro i l h
        apply s.injective
        rw [← hj i,← hj l]
        exact congrArg (fun n=>endCompactWord p (d n)) (congrArg Fin.val h)
      have e := Fintype.card_le_of_injective f fi
      simp only [Fintype.card_fin] at e
      omega
    exact ⟨⟨z k,Nat.lt_succ_of_le ok⟩,(endCompactSpike_truth _ _).2 rfl⟩
  have mem : u∈endCompactThinnedBank Q := by
    refine ⟨(p,fun k=>endCompactSpike (z k),u),⟨subset_closure ?_,hOn,cap⟩,rfl⟩
    exact ⟨(p,z),hpz,rfl⟩
  refine ⟨u,mem,?_,?_⟩
  · rw [uv]
    exact Set.infinite_range_of_injective vi
  · rw [uv]
    rintro _ ⟨k,rfl⟩
    exact stay k

#print axioms endCompact_thinned_infinite_witness
#print axioms endCompact_thin_infinite_branch
end
end InvariantsUniversality.Chapter18
