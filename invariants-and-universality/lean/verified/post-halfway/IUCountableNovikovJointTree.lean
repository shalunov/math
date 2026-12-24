import IUPrimeChainAnalyticPruning493

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.CountableNovikov
open PrimeExtension PrimeChain

def jointDigit (m j k : ℕ) : ℕ :=
  if h : j≤m then
    ((Encodable.decode (α:=Fin (m+1)→ℕ) k).getD (fun _=>0)) ⟨j,Nat.lt_succ_of_le h⟩
  else 0

@[simp] theorem jointDigit_encode (m j : ℕ) (h : j≤m) (z : Fin (m+1)→ℕ) :
    jointDigit m j (Encodable.encode z) = z ⟨j,Nat.lt_succ_of_le h⟩ := by
  simp [jointDigit,h,Encodable.encodek]

def jointLocalPath (j : ℕ) : List ℕ→List ℕ
  | [] => []
  | k::u => if j≤u.length then jointDigit u.length j k :: jointLocalPath j u else jointLocalPath j u

@[simp] theorem jointLocalPath_length (j : ℕ) (u : List ℕ) :
    (jointLocalPath j u).length=u.length-j := by
  induction u with
  | nil => simp [jointLocalPath]
  | cons k u ih =>
    rw [jointLocalPath]
    split_ifs with h
    · simp only [List.length_cons,ih]
      omega
    · rw [ih,List.length_cons]
      omega

def jointWitness (q : BaireTape) (j : ℕ) : BaireTape :=
  fun n=>jointDigit (j+n) j (q (j+n))

theorem jointLocalPath_reads (q : BaireTape) (j n : ℕ) :
    jointLocalPath j (naturalPath q (j+n)) = naturalPath (jointWitness q j) n := by
  induction n with
  | zero =>
    have h : (jointLocalPath j (naturalPath q (j+0))).length=0 := by simp
    exact List.length_eq_zero_iff.mp h
  | succ n ih =>
    rw [Nat.add_succ]
    change (if j≤(naturalPath q (j+n)).length then
      jointDigit (naturalPath q (j+n)).length j (q (j+n)) :: jointLocalPath j (naturalPath q (j+n))
      else jointLocalPath j (naturalPath q (j+n))) =
      jointWitness q j n :: naturalPath (jointWitness q j) n
    simp [jointWitness,ih]

theorem naturalPath_drop_add (q : BaireTape) (n k : ℕ) :
    (naturalPath q (n+k)).drop k = naturalPath q n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ]
    change (q (n+k)::naturalPath q (n+k)).drop (k+1) = naturalPath q n
    simpa only [List.drop_succ_cons] using ih

variable {A : ℕ→Set Cantor}

/-- Read all scheduled witness rows at every older suffix of a finite
reverse-time joint record. The common parameter is not encoded in the
record: its possible values form a descending compact family. -/
def jointParameterBody (T : ∀ j,AnalyticWitnessTree (A j)) (u : List ℕ) : Set Cantor :=
  {x | ∀ k j,x∈(T j).node (jointLocalPath j (u.drop k))}

theorem jointParameterBody_closed (T : ∀ j,AnalyticWitnessTree (A j)) (u : List ℕ) :
    IsClosed (jointParameterBody T u) := by
  have eq : jointParameterBody T u = ⋂ k : ℕ, ⋂ j : ℕ,(T j).node (jointLocalPath j (u.drop k)) := by
    ext x
    simp only [jointParameterBody,mem_ofPred_eq,mem_iInter]
  rw [eq]
  exact isClosed_iInter (fun k=>isClosed_iInter (fun j=>(T j).closed_node _))

theorem jointParameterBody_antitone (T : ∀ j,AnalyticWitnessTree (A j)) (q : BaireTape)
    {m n : ℕ} (h : m≤n) :
    jointParameterBody T (naturalPath q n) ⊆ jointParameterBody T (naturalPath q m) := by
  intro x hx k j
  have eq : (naturalPath q n).drop (n-m) = naturalPath q m := by
    have h' := naturalPath_drop_add q m (n-m)
    simpa only [show m+(n-m)=n by omega] using h'
  have hh := hx ((n-m)+k) j
  have e : (naturalPath q n).drop ((n-m)+k) = (naturalPath q m).drop k := by
    rw [← List.drop_drop,eq]
  simpa only [e] using hh

def jointRecordTree (T : ∀ j,AnalyticWitnessTree (A j)) : Set (List ℕ) :=
  {u | (jointParameterBody T u).Nonempty}

theorem jointRecordTree_no_branch (T : ∀ j,AnalyticWitnessTree (A j))
    (no : (⋂ j,A j)=∅) : ¬∃ q : BaireTape,∀ n,naturalPath q n∈jointRecordTree T := by
  rintro ⟨q,hq⟩
  let D (n : ℕ) := jointParameterBody T (naturalPath q n)
  have cl (n : ℕ) : IsClosed (D n) := jointParameterBody_closed T _
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
    (fun n=>jointParameterBody_antitone T q (Nat.le_succ n)) hq (cl 0).isCompact cl
  have hh (j : ℕ) : x∈A j := by
    refine ((T j).actual x).mpr ⟨jointWitness q j,fun n=>?_⟩
    have h := (mem_iInter.mp hx (j+n)) 0 j
    rw [List.drop_zero,jointLocalPath_reads] at h
    exact h
  have h : x∈⋂ j,A j := mem_iInter.mpr hh
  rw [no] at h
  exact h

end InvariantsUniversality.CountableNovikov
