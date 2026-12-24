import IUEndNumberPrintedOccurrences

open Set Function Filter Topology
open scoped Classical Topology
namespace InvariantsUniversality.Chapter18
noncomputable section

abbrev EndCompactLetter := Bool×Bool
abbrev EndCompactNode := List EndCompactLetter
abbrev EndCompactBranch := ℕ→EndCompactLetter
abbrev EndCompactBankSpace := EndCompactNode→Bool

scoped instance : TopologicalSpace EndCompactNode := ⊥
scoped instance : DiscreteTopology EndCompactNode := ⟨rfl⟩

def endCompactWord (p : EndCompactBranch) (n : ℕ) : EndCompactNode :=
  List.ofFn (fun k : Fin n=>p k.val)

def endCompactBranchNodes (p : EndCompactBranch) : Set EndCompactNode :=
  Set.range (endCompactWord p)

def endCompactReadBank (u : EndCompactBankSpace) : Set EndCompactNode :=
  {t | u t=true}

theorem endCompactWord_length (p : EndCompactBranch) (n : ℕ) :
    (endCompactWord p n).length=n := List.length_ofFn

theorem endCompactWord_get (p : EndCompactBranch) (n k : ℕ)
    (h : k<(endCompactWord p n).length) : (endCompactWord p n)[k]=p k :=
  List.getElem_ofFn h

theorem endCompactWord_prefix {p : EndCompactBranch} {n m : ℕ} (h : n≤m) :
    endCompactWord p n <+: endCompactWord p m := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · rw [List.length_take,endCompactWord_length,endCompactWord_length,min_eq_left h]
  · intro k hk hk'
    rw [endCompactWord_get,List.getElem_take,endCompactWord_get]

theorem endCompactWord_eq_of_mem {p : EndCompactBranch} {t : EndCompactNode}
    (h : t∈endCompactBranchNodes p) : endCompactWord p t.length=t := by
  obtain ⟨n,rfl⟩ := h
  rw [endCompactWord_length]

theorem endCompactWord_prefix_of_eq {p q : EndCompactBranch} {n : ℕ}
    (h : ∀ k<n,p k=q k) : endCompactWord p n=endCompactWord q n := by
  apply List.ext_getElem
  · simp only [endCompactWord_length]
  · intro k hk hk'
    exact (endCompactWord_get p n k hk).trans ((h k (endCompactWord_length p n ▸ hk)).trans
      (endCompactWord_get q n k hk').symm)

theorem endCompactWord_continuous (n : ℕ) : Continuous (fun p=>endCompactWord p n) := by
  have h : Continuous (fun (p : EndCompactBranch) (i : Fin n)=>p i.val) :=
    continuous_pi (fun i=>continuous_apply i.val)
  have r : Continuous (List.ofFn : (Fin n→EndCompactLetter)→EndCompactNode) := continuous_of_discreteTopology
  exact r.comp h

def EndCompactAntichain (A : Set EndCompactNode) : Prop :=
  ∀ ⦃x y⦄,x∈A→y∈A→x <+: y→x=y

theorem endCompact_antichain_closed :
    IsClosed {u : EndCompactBankSpace | EndCompactAntichain (endCompactReadBank u)} := by
  have eq : {u : EndCompactBankSpace | EndCompactAntichain (endCompactReadBank u)} =
      ⋂ (t : EndCompactNode) (s : EndCompactNode),
        if t <+: s ∧ t≠s then {u : EndCompactBankSpace | u t=false ∨ u s=false} else Set.univ := by
    ext u
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h t s
      split
      · rename_i bad
        change u t=false ∨ u s=false
        by_contra! hn
        exact bad.2 (h (Bool.eq_true_of_not_eq_false hn.1) (Bool.eq_true_of_not_eq_false hn.2) bad.1)
      · exact mem_univ _
    · intro h t s ht hs ts
      by_contra ne
      have e := h t s
      rw [ite_eq_left ⟨ts,ne⟩] at e
      change u t=false ∨ u s=false at e
      change u t=true at ht
      change u s=true at hs
      rw [ht,hs] at e
      exact (by simp at e)
  rw [eq]
  refine isClosed_iInter fun t=>isClosed_iInter fun s=>?_
  split
  · have ct : Continuous (fun u : EndCompactBankSpace=>u t) := continuous_apply t
    have cs : Continuous (fun u : EndCompactBankSpace=>u s) := continuous_apply s
    exact ((isClosed_singleton (x:=false)).preimage ct).union
      ((isClosed_singleton (x:=false)).preimage cs)
  · exact isClosed_univ

/-- Actual pair alphabet, equivalent to separate first and second branches. -/
def endCompactBranchPair : EndCompactBranch ≃ (ℕ→Bool)×(ℕ→Bool) where
  toFun p := (fun k=>(p k).1,fun k=>(p k).2)
  invFun p := fun k=>(p.1 k,p.2 k)
  left_inv p := by funext n; exact Prod.eta (p n)
  right_inv p := rfl

def endCompactRectangleRequest (x : ℕ→Bool) : EndCompactBankSpace :=
  fun w=>decide (List.map Prod.fst w=List.ofFn (fun k : Fin w.length=>x k.val))

theorem endCompact_rectangleRequest_continuous : Continuous endCompactRectangleRequest := by
  apply continuous_pi
  intro w
  have h : Continuous (fun x : ℕ→Bool=>fun k : Fin w.length=>x k.val) :=
    continuous_pi (fun k=>continuous_apply k.val)
  exact (continuous_of_discreteTopology (f:=fun f : Fin w.length→Bool=>
    decide (List.map Prod.fst w=List.ofFn f))).comp h

theorem endCompact_prefix_in_request_iff (x : ℕ→Bool) (p : EndCompactBranch) (n : ℕ) :
    endCompactRectangleRequest x (endCompactWord p n)=true ↔
      ∀ k<n,(p k).1=x k := by
  unfold endCompactRectangleRequest
  rw [decide_eq_true_eq]
  let w := endCompactWord p n
  change List.map Prod.fst w=List.ofFn (fun k : Fin w.length=>x k.val) ↔ ∀ k<n,(p k).1=x k
  constructor
  · intro eq k hk
    have hk' : k<w.length := (endCompactWord_length p n).symm ▸ hk
    have e := List.getElem_of_eq eq (show k<(List.map Prod.fst w).length by simpa only [List.length_map] using hk')
    rw [List.getElem_map,endCompactWord_get,List.getElem_ofFn] at e
    exact e
  · intro hh
    apply List.ext_getElem
    · rw [List.length_map,List.length_ofFn]
    · intro k hk hk'
      rw [List.getElem_map,endCompactWord_get,List.getElem_ofFn]
      exact hh k (by simpa only [List.length_map,w,endCompactWord_length] using hk)

#print axioms endCompact_antichain_closed
#print axioms endCompact_prefix_in_request_iff
end
end InvariantsUniversality.Chapter18
