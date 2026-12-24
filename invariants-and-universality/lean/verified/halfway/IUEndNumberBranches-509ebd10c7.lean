import IUEndUniversalPrintedCorollary

open Set Function Ordinal Order MeasureTheory Topology Filter
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
noncomputable section
universe u

abbrev EndNumberTree := List Bool
abbrev EndNumberBranches := ℕ→Bool

def endNumberWord (x : EndNumberBranches) (n : ℕ) : EndNumberTree :=
  List.ofFn (fun i : Fin n=>x i.val)

theorem endNumberWord_length (x : EndNumberBranches) (n : ℕ) :
    (endNumberWord x n).length=n := List.length_ofFn

theorem endNumberWord_get (x : EndNumberBranches) (n k : ℕ)
    (h : k<(endNumberWord x n).length) :
    (endNumberWord x n)[k]=x k := List.getElem_ofFn h

def endNumberBranch (x : EndNumberBranches) : Set EndNumberTree := Set.range (endNumberWord x)

def EndNumberAntichain (A : Set EndNumberTree) : Prop :=
  ∀ ⦃x y⦄,x∈A→y∈A→x <+: y→x=y

theorem endNumberWord_prefix {x : EndNumberBranches} {n m : ℕ} (h : n≤m) :
    endNumberWord x n <+: endNumberWord x m := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · rw [List.length_take,endNumberWord_length,endNumberWord_length,min_eq_left h]
  · intro k hk hk'
    rw [endNumberWord_get,List.getElem_take,endNumberWord_get]

theorem endNumber_antichain_meets_branch_finitely
    {A : Set EndNumberTree} (hA : EndNumberAntichain A) (x : EndNumberBranches) :
    (A∩endNumberBranch x).Finite := by
  by_cases hN : (A∩endNumberBranch x).Nonempty
  · obtain ⟨a,ha⟩ := hN
    apply (Set.finite_singleton a).subset
    rintro b ⟨hb,⟨m,rfl⟩⟩
    obtain ⟨n,hn⟩ := ha.2
    rcases le_total m n with h|h
    · exact hA hb ha.1 (hn ▸ endNumberWord_prefix h)
    · exact (hA ha.1 hb (hn ▸ endNumberWord_prefix h)).symm
  · have e : A∩endNumberBranch x=∅ := Set.not_nonempty_iff_eq_empty.1 hN
    rw [e]
    exact Set.finite_empty

theorem endNumber_antichainBank_closed :
    IsClosed {c : EndNumberTree→Bool |
      EndNumberAntichain {t | c t=true}} := by
  have eq : {c : EndNumberTree→Bool | EndNumberAntichain {t | c t=true}} =
      ⋂ (x : EndNumberTree) (y : EndNumberTree),
        if x <+: y ∧ x≠y then {c : EndNumberTree→Bool | c x=false ∨ c y=false} else Set.univ := by
    ext c
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h x y
      split
      · rename_i bad
        change c x=false ∨ c y=false
        by_contra! hf
        apply bad.2
        exact h (Bool.eq_true_of_not_eq_false hf.1) (Bool.eq_true_of_not_eq_false hf.2) bad.1
      · exact mem_univ _
    · intro h x y hx hy he
      by_contra hn
      have cxy := h x y
      rw [ite_eq_left ⟨he,hn⟩] at cxy
      simp only [mem_ofPred_eq] at cxy
      rw [show c x=true from hx,show c y=true from hy] at cxy
      exact (by simp at cxy)
  rw [eq]
  refine isClosed_iInter fun x=>isClosed_iInter fun y=>?_
  split
  · have cx : Continuous (fun c : EndNumberTree→Bool=>c x) := continuous_apply x
    have cy : Continuous (fun c : EndNumberTree→Bool=>c y) := continuous_apply y
    have hx := (isClosed_singleton (x:=false)).preimage cx
    have hy := (isClosed_singleton (x:=false)).preimage cy
    exact hx.union hy
  · exact isClosed_univ

/-- A genuinely independent sequence of nodes past strictly increasing
separation coordinates from one limiting branch. -/
theorem endNumber_infinite_branches_split
    {A : Set EndNumberBranches} (hA : A.Infinite) :
    ∃ (p : EndNumberBranches) (x : ℕ→EndNumberBranches) (k : ℕ→ℕ),StrictMono k ∧
      (∀ n,x n∈A) ∧ (∀ n,x n (k n)≠p (k n)) ∧
      ∀ n m,n<m→x m (k n)=p (k n) := by
  let b (n : ℕ) : EndNumberBranches := (Set.Infinite.natEmbedding A hA n).val
  have bi : Injective b := Subtype.val_injective.comp (Set.Infinite.natEmbedding A hA).injective
  obtain ⟨p,i,hi,c⟩ := CompactSpace.tendsto_subseq b
  let q := b∘i
  have qi : Injective q := bi.comp hi.injective
  have step (d : ℕ) : ∃ x∈A,(∀ j<d,x j=p j) ∧ ∃ k,x k≠p k := by
    have event (j : Fin d) : ∀ᶠ n in atTop,q n j.val=p j.val := by
      have cj := (tendsto_pi_nhds.1 c) j.val
      rw [nhds_discrete] at cj
      exact tendsto_pure.1 cj
    obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_all.2 event)
    have chooseN : ∃ n,N≤n ∧ q n≠p := by
      by_cases h : q N=p
      · refine ⟨N+1,Nat.le_succ N,fun e=>?_⟩
        exact Nat.succ_ne_self N (qi (e.trans h.symm))
      · exact ⟨N,le_rfl,h⟩
    obtain ⟨n,hn,neq⟩ := chooseN
    refine ⟨q n,(Set.Infinite.natEmbedding A hA (i n)).property,fun j hj=>hN n hn ⟨j,hj⟩,?_⟩
    by_contra! h
    exact neq (funext h)
  choose x hx later hit using step
  choose k hk using hit
  let d : ℕ→ℕ := Nat.rec 0 (fun _ i=>k i+1)
  have before (n : ℕ) : d n≤k (d n) := by
    by_contra! h
    exact hk (d n) (later (d n) (k (d n)) h)
  have dinc : StrictMono d := strictMono_nat_of_lt_succ fun n=>
    Nat.lt_succ_of_le (before n)
  have kinc : StrictMono (k∘d) := strictMono_nat_of_lt_succ fun n=>
    (show k (d n)<d (n+1) from Nat.lt_succ_self _).trans_le (before (n+1))
  exact ⟨p,x∘d,k∘d,kinc,fun n=>hx (d n),fun n=>hk (d n),fun n m h=>
    later (d m) (k (d n)) ((show k (d n)<d (n+1) from Nat.lt_succ_self _).trans_le
      (dinc.monotone (Nat.succ_le_of_lt h)))⟩

/-- Every one vector satisfying the antichain bounds reaches the first
endpoint on only finitely many actual branches. The separation positions
are protected before selecting a high-valued node on each branch. -/
theorem endNumber_finitely_many_reached_branches {ell : Ordinal.{u}}
    (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell) (cof : ∀ k<ell,∃ n,k<r n)
    (v : EndNumberTree→Ordinal.{u}) (hv : ∀ t,v t<ell)
    (ant : ∀ A,EndNumberAntichain A→Chapter1.cut v A<ell) :
    {x : EndNumberBranches | Chapter1.cut v (endNumberBranch x)=ell}.Finite := by
  by_contra inf
  let G := {x : EndNumberBranches | Chapter1.cut v (endNumberBranch x)=ell}
  obtain ⟨p,x,k,inc,hx,hk,sep⟩ := endNumber_infinite_branches_split (A:=G) inf
  have node (n : ℕ) : ∃ l,k n<l ∧ r n<v (endNumberWord (x n) l) := by
    let score (l : Fin (k n+1)) := v (endNumberWord (x n) l.val)
    obtain ⟨d,hd⟩ := Finite.exists_max score
    let b := max (r n) (score d)
    have bl : b<ell := max_lt (hr n) (hv _)
    have ex : ∃ t∈endNumberBranch (x n),b<v t := by
      by_contra! h
      have le := (Chapter1.cut_le_iff (fun t=>(hv t).le) (endNumberBranch (x n))).2 h
      have eq : Chapter1.cut v (endNumberBranch (x n))=ell := hx n
      exact bl.not_ge (eq ▸ le)
    obtain ⟨_,⟨l,rfl⟩,lt⟩ := ex
    refine ⟨l,?_,(le_max_left _ _).trans_lt lt⟩
    by_contra! h
    have le : v (endNumberWord (x n) l)≤score d := hd ⟨l,Nat.lt_succ_of_le h⟩
    exact lt.not_ge (le.trans (le_max_right _ _))
  choose l hl high using node
  let w (n : ℕ) := endNumberWord (x n) (l n)
  have bad (n m : ℕ) (nm : n<m) : ¬w n <+: w m ∧ ¬w m <+: w n := by
    have a : k n<(w n).length := by simpa only [w,endNumberWord_length] using hl n
    have b : k n<(w m).length := by
      simpa only [w,endNumberWord_length] using (inc nm).trans (hl m)
    constructor
    · intro h
      have e := h.getElem a
      rw [endNumberWord_get,endNumberWord_get,sep n m nm] at e
      exact hk n e
    · intro h
      have e := h.getElem b
      rw [endNumberWord_get,endNumberWord_get,sep n m nm] at e
      exact hk n e.symm
  have anti : EndNumberAntichain (range w) := by
    rintro _ _ ⟨n,rfl⟩ ⟨m,rfl⟩ h
    rcases lt_trichotomy n m with h'|h'|h'
    · exact ((bad n m h').1 h).elim
    · rw [h']
    · exact ((bad m n h').2 h).elim
  have lt := ant (range w) anti
  obtain ⟨n,hn⟩ := cof _ lt
  exact (hn.trans (high n)).not_ge (Chapter1.le_cut (fun t=>(hv t).le) (mem_range_self n))

#print axioms endNumber_antichainBank_closed
#print axioms endNumber_infinite_branches_split
#print axioms endNumber_finitely_many_reached_branches
end
end InvariantsUniversality.Chapter18
