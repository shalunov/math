import IUGregoryActualAtomFreshSlotCertified
import IUGregoryActualOriginalAddressEqualityTape
import IUGregoryActualOriginalMarkedSymbolTest
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

/-- Bounded literal succession through the actual omega object,
with a certified numeral at each of the finitely many steps. -/
def numeralShiftF : (d : ℕ) → {m : ℕ} → Fin m → Fin m → Fin m → DeltaFormula m
  | 0, _, _, input, output => .equal output input
  | d+1, _, omega, input, output =>
    bExists omega (fun up mid=>(actualNumeralSuccessorF (up input) mid).and
      (numeralShiftF d (up omega) mid (up output)))

theorem realize_numeralShiftF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (d : ℕ) {m : ℕ} (omegaAt input output : Fin m) (t : Fin m→ℕ)
    (i : ℕ) (hOmega : t omegaAt=omega) (hInput : t input=nums i) :
    (numeralShiftF d omegaAt input output).realize (rawMem E) t ↔ t output=nums (i+d) := by
  induction d generalizing m i with
  | zero =>
    simp [numeralShiftF,DeltaFormula.realize,hInput]
  | succ d ih =>
    simp only [numeralShiftF,realize_bExists,DeltaFormula.realize,realize_actualNumeralSuccessorF,
      Fin.snoc_castSucc,Fin.snoc_last]
    constructor
    · rintro ⟨mid,_hMid,successor,rest⟩
      have value : mid=nums (i+1) := by
        apply ext
        intro x
        have h := successor x
        rw [hInput] at h
        exact h.trans (H.2.1 i x).symm
      have e := (ih omegaAt.castSucc (Fin.last m) output.castSucc (Fin.snoc t mid)
        (i+1) (by simpa using hOmega) (by simpa using value)).mp rest
      have eq : (i+1)+d=i+(d+1) := by omega
      simpa only [Fin.snoc_castSucc,eq] using e
    · intro h
      let mid := nums (i+1)
      refine ⟨mid,?_ ,?_ ,?_⟩
      · rw [hOmega]
        exact (H.2.2 _).mpr ⟨i+1,rfl⟩
      · intro x
        rw [hInput]
        exact H.2.1 i x
      · apply (ih omegaAt.castSucc (Fin.last m) output.castSucc (Fin.snoc t mid)
          (i+1) (by simpa using hOmega) (by simp [mid])).mpr
        have eq : (i+1)+d=i+(d+1) := by omega
        simpa only [Fin.snoc_castSucc,eq] using h

/-- Literal lower signature: the reserved zero symbol is fixed.
Every positive numeral moves by exactly five, and no non-numeral
address is assumed syntax. Slots are omega, zero, input, output. -/
def fixedLowerSymbolF : DeltaFormula 4 :=
  ((DeltaFormula.equal 2 1).and (.equal 3 1)).bOr
    ((DeltaFormula.equal 2 1).neg.and (numeralShiftF 5 0 2 3))

end DeltaFormula

def fixedLowerNumeralLabel (l : ℕ) : ℕ :=
  if l=0 then 0 else l+5

theorem OmegaStandard.fixed_lower_symbol_exact
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (l out : ℕ) :
    DeltaFormula.fixedLowerSymbolF.realize (rawMem E) ![omega,nums 0,nums l,out] ↔
      out=nums (fixedLowerNumeralLabel l) := by
  have shift :
      (DeltaFormula.numeralShiftF 5 0 2 3).realize (rawMem E) ![omega,nums 0,nums l,out] ↔
      out=nums (l+5) :=
    DeltaFormula.realize_numeralShiftF H ext 5 0 2 3 ![omega,nums 0,nums l,out] l rfl rfl
  simp only [DeltaFormula.fixedLowerSymbolF,DeltaFormula.realize_bOr,DeltaFormula.realize]
  change ((nums l=nums 0 ∧ out=nums 0) ∨
     (nums l≠nums 0 ∧ (DeltaFormula.numeralShiftF 5 0 2 3).realize (rawMem E)
       ![omega,nums 0,nums l,out])) ↔ _
  rw [shift,H.nat_injective.eq_iff]
  by_cases h : l=0 <;> simp [fixedLowerNumeralLabel,h,H.nat_injective.eq_iff]

/-- Actual identity is unchanged, at arity two; off-arity zero
remains false. An ordinary predicate becomes the exact old label
plus five on the same assignment. -/
theorem fixedLowerAtom_tape_read {D : Type u} (nums : ℕ→ℕ) (inj : Injective nums)
    (I : RelationTape D) (k l : ℕ) (t : Fin k→D) :
    addressEqualityTape nums I k (nums (fixedLowerNumeralLabel l)) t ↔
      addressEqualityTape nums (fun k l t=>I k (l+5) t) k (nums l) t := by
  rw [addressEqualityTape_at nums inj,addressEqualityTape_at nums inj]
  cases l with
  | zero => rfl
  | succ l => simp only [fixedLowerNumeralLabel,ite_eq_right (Nat.succ_ne_zero l),actualEqualityTape]

/-- Actual atomic lower-language move. The old argument graph and
arity are retained; only the bounded certified numeral-label rule
is changed, with literal pairing supplying the new physical frame. -/
theorem actual_atomic_fixed_lower_shift
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega atom n k l p : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (pair : ∀ a b,∃ c,ModelsSetPair (rawMem E) c a b)
    {args : Fin k→Fin n} (stamp : TypedRawAtomTape (E:=E) nums p atom (nums l) args)
    (marked : RawBank.OriginalNumeralSymbol nums k (nums l)) :
    ∃ out,TypedRawAtomTape (E:=E) nums out atom (nums (fixedLowerNumeralLabel l)) args ∧
      RawBank.OriginalNumeralSymbol nums k (nums (fixedLowerNumeralLabel l)) ∧
      DeltaFormula.fixedLowerSymbolF.realize (rawMem E)
        ![omega,nums 0,nums l,nums (fixedLowerNumeralLabel l)] := by
  obtain ⟨g,⟨q,r,hP,hQ,hR⟩,hGraph⟩ := stamp
  obtain ⟨movedMiddle,hMiddle⟩ := pair (nums (fixedLowerNumeralLabel l)) r
  obtain ⟨out,hOut⟩ := pair atom movedMiddle
  refine ⟨out,⟨g,⟨movedMiddle,r,hOut,hMiddle,hR⟩,hGraph⟩,?_,?_⟩
  · cases l with
    | zero => simpa [fixedLowerNumeralLabel] using marked
    | succ l =>
      refine Or.inl ⟨l+5,?_⟩
      have shifted : fixedLowerNumeralLabel (Nat.succ l) = Nat.succ l + 5 :=
        ite_eq_right (Nat.succ_ne_zero l)
      exact congrArg nums ((show (l + 5) + 1 = Nat.succ l + 5 from rfl).trans shifted.symm)
  · exact (H.fixed_lower_symbol_exact ext l (nums (fixedLowerNumeralLabel l))).mpr rfl

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.fixed_lower_symbol_exact
#print axioms InvariantsUniversality.GregoryFragment.fixedLowerAtom_tape_read
#print axioms InvariantsUniversality.GregoryFragment.actual_atomic_fixed_lower_shift
