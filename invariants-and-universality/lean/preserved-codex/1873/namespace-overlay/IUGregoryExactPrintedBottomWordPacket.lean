import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Lean.Elab.Tactic.Omega

namespace InvariantsUniversality.Chapter4.Interval1873Gregory
open Set Function Order Topology
open scoped Classical
noncomputable section

abbrev PrintedCantor := ℕ→Bool

structure PrintedBottomWordCode where
  encode : ∀ (m n : ℕ), (Fin n→PrintedCantor) → PrintedCantor
  continuous_slice : ∀ m n, Continuous (encode m n)
  disjoint_slices : ∀ m n j k, (m,n)≠(j,k) → Disjoint (range (encode m n)) (range (encode j k))
  each_injective : ∀ m n, Injective (encode m n)

def printedWordPacket (n : ℕ) (x : Fin n→PrintedCantor) (k : ℕ) : Bool :=
  let z := Nat.unpair k
  if h : z.1<n then x ⟨z.1,h⟩ z.2 else false

theorem printedWordPacket_injective (n : ℕ) : Injective (printedWordPacket n) := by
  intro x y h
  funext i j
  have e := congrFun h (Nat.pair i.1 j)
  simpa [printedWordPacket,Nat.unpair_pair,i.2] using e

theorem printedWordPacket_continuous (n : ℕ) : Continuous (printedWordPacket n) := by
  refine continuous_pi (fun k => ?_)
  unfold printedWordPacket
  by_cases h : (Nat.unpair k).1<n
  · simp only [dite_eq_left h]
    exact (continuous_apply (Nat.unpair k).2).comp (continuous_apply (⟨(Nat.unpair k).1,h⟩ : Fin n))
  · simp only [dite_eq_right h]
    exact continuous_const

def printedLengthTag (n : ℕ) (x : PrintedCantor) (k : ℕ) : Bool :=
  if k<n then true else if k=n then false else x (k-(n+1))

theorem printedLengthTag_readsLen {n m : ℕ} {x y : PrintedCantor}
    (h : printedLengthTag n x = printedLengthTag m y) : n=m := by
  rcases lt_trichotomy n m with hn|he|hm
  · have e := congrFun h n
    simp [printedLengthTag,hn,ne_of_lt hn] at e
  · exact he
  · have e := congrFun h m
    simp [printedLengthTag,hm,ne_of_gt hm] at e

theorem printedLengthTag_injective (n : ℕ) : Injective (printedLengthTag n) := by
  intro x y h
  funext k
  have e := congrFun h (n+1+k)
  have hlt : n<n+1+k := by omega
  have he : n+1+k-(n+1)=k := by omega
  simpa only [printedLengthTag,not_lt_of_ge hlt.le,ne_of_gt hlt,ite_false,he] using e

theorem printedLengthTag_continuous (n : ℕ) : Continuous (printedLengthTag n) := by
  refine continuous_pi (fun k => ?_)
  unfold printedLengthTag
  by_cases h : k<n
  · simp only [ite_eq_left h]; exact continuous_const
  · simp only [ite_eq_right h]
    by_cases h' : k=n
    · simp only [ite_eq_left h']; exact continuous_const
    · simp only [ite_eq_right h']; exact continuous_apply _

/-- Restrict the already constructed common finite-test word bank to
finite words. Its injection on the single m-labelled Cantor packet
gives all disjoint lengths without using a separate Baire bank. -/
def printedBottomCodeFromBank (p : ℕ→PrintedCantor→PrintedCantor)
    (hp : Injective (fun z : ℕ×PrintedCantor => p z.1 z.2))
    (hC : ∀ m, Continuous (p m)) : PrintedBottomWordCode where
  encode m n x := p m (printedLengthTag n (printedWordPacket n x))
  continuous_slice m n := (hC m).comp
    ((printedLengthTag_continuous n).comp (printedWordPacket_continuous n))
  disjoint_slices := by
    intro m n j k h
    refine Set.disjoint_left.mpr (fun z hz hZ => ?_)
    obtain ⟨x,hx⟩ := hz
    obtain ⟨y,hy⟩ := hZ
    have eq := @hp (m,printedLengthTag n (printedWordPacket n x))
      (j,printedLengthTag k (printedWordPacket k y)) (hx.trans hy.symm)
    exact h (Prod.ext (congrArg (fun q : ℕ × PrintedCantor => q.1) eq) (printedLengthTag_readsLen (congrArg (fun q : ℕ × PrintedCantor => q.2) eq)))
  each_injective m n := by
    intro x y h
    have eq := @hp (m,printedLengthTag n (printedWordPacket n x))
      (m,printedLengthTag n (printedWordPacket n y)) h
    exact printedWordPacket_injective n (printedLengthTag_injective n
      (congrArg (fun a : ℕ × PrintedCantor => a.2) eq))

end
end InvariantsUniversality.Chapter4.Interval1873Gregory
#print axioms InvariantsUniversality.Chapter4.Interval1873Gregory.printedBottomCodeFromBank
