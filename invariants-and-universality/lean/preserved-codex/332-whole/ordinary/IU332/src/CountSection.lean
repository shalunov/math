import CountReadout
import CountChains
import CountSizes

/-! Explicit continuous right inverse to the Borel lift on the literal graph. -/
namespace InvariantsUniversality.CountArity
open Set Function

def chainRow (n k : ℕ) : Row :=
  fun j => some (poolPoint n (min (Nat.unpair j).1 k) (Nat.unpair j).2)

theorem read_chainRow (n k : ℕ) : read (chainRow n k) = chain n k := by
  ext x
  constructor
  · rintro ⟨j,h⟩
    exact ⟨_,_,min_le_right _ _,Option.some.inj h⟩
  · rintro ⟨i,j,h,rfl⟩
    exact ⟨Nat.pair i j, by simp [chainRow,min_eq_left h]⟩

def blank : Row := fun _ => none

theorem read_blank : read blank = ∅ := by ext x; simp [read,blank]

/-- The entry at pair(n,k) depends on the single bit r(n). -/
def encode (r : Cantor) (j : ℕ) : Row :=
  if (Nat.unpair j).2 < width r (Nat.unpair j).1 then
    chainRow (Nat.unpair j).1 (Nat.unpair j).2 else blank

theorem continuous_encode : Continuous encode := by
  apply continuous_pi
  intro j
  let n := (Nat.unpair j).1
  let k := (Nat.unpair j).2
  let u (bit : Bool) : Row := if k < 2*n+2+(if bit then 1 else 0) then chainRow n k else blank
  exact (show Continuous u from continuous_of_discreteTopology).comp (continuous_apply n)

theorem rows_encode (r : Cantor) : rows (encode r) = range (model r) := by
  ext s
  constructor
  · rintro ⟨j,hj,rfl⟩
    by_cases h : (Nat.unpair j).2 < width r (Nat.unpair j).1
    · refine ⟨⟨(Nat.unpair j).1,⟨(Nat.unpair j).2,h⟩⟩,?_⟩
      simp only [encode,ite_eq_left h,read_chainRow,model]
    · change (read (encode r j)).Infinite at hj
      simp only [encode,ite_eq_right h,read_blank] at hj
      exact (hj finite_empty).elim
  · rintro ⟨⟨n,k⟩,rfl⟩
    refine ⟨Nat.pair n k.val,?_,?_⟩
    · change (read (encode r (Nat.pair n k.val))).Infinite
      simp only [encode,Nat.unpair_pair,ite_eq_left k.isLt,read_chainRow]
      exact chain_infinite _ _
    · simp only [encode,Nat.unpair_pair,ite_eq_left k.isLt,read_chainRow,model]

theorem section_spec (r : Cantor) : Valid (encode r) ∧ readout (encode r) = r := by
  obtain ⟨inj,_,edges⟩ := model_spec r
  obtain ⟨_,inf,eq⟩ := sizes r inj edges
  refine ⟨⟨?_,by rw [rows_encode]; exact inf⟩,?_⟩
  · intro j
    unfold encode
    split
    · right
      change (read (chainRow _ _)).Infinite
      rw [read_chainRow]
      exact chain_infinite _ _
    · exact Or.inl read_blank
  · rw [readout,rows_encode]
    exact eq

end InvariantsUniversality.CountArity
