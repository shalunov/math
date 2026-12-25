import IUGregoryActualRawNumeralSuccessor
import IUGregoryActualCanonicalOmegaStandard

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment.DeltaFormula

/-- Bounded numeral recognition with no ambient name supplied for
the fixed digit. The only distinguished parameter is the actual
omega object. This is finite source recursion on the fixed digit,
not recursion hidden in the semantics of the ambient model. -/
def isActualNumeralF : (d : ℕ)→{n : ℕ}→Fin n→Fin n→DeltaFormula n
  | 0,_,_,atDigit => bAll atDigit (fun _ z=>(DeltaFormula.equal z z).neg)
  | d+1,_,omega,atDigit => bExists omega (fun up prev =>
      (isActualNumeralF d (up omega) prev).and
        (actualNumeralSuccessorF prev (up atDigit)))

theorem realize_isActualNumeralF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (d : ℕ) {n : ℕ} (om digit : Fin n) (t : Fin n→ℕ) (hOm : t om=omega) :
    (isActualNumeralF d om digit).realize (rawMem E) t ↔ t digit=nums d := by
  let R := rawMem E
  have empty (x : ℕ) : ¬R x (nums 0) :=
    fun hx=>Bool.false_ne_true ((H.1 x).symm.trans hx)
  induction d generalizing n with
  | zero =>
    rw [isActualNumeralF,realize_bAll]
    simp only [DeltaFormula.realize,Fin.snoc_last]
    change (∀ x,rawMem E x (t digit)→¬ True) ↔ t digit=nums 0
    constructor
    · intro h
      apply ext
      intro x
      exact ⟨fun hx=>((h x hx) True.intro).elim,fun hx=>(empty x hx).elim⟩
    · intro eq
      rw [eq]
      exact fun x hx _=>empty x hx
  | succ d ih =>
    simp only [isActualNumeralF,realize_bExists,DeltaFormula.realize,
      realize_actualNumeralSuccessorF,Fin.snoc_castSucc,Fin.snoc_last]
    constructor
    · rintro ⟨prev,_,hPrev,hSucc⟩
      have e : prev=nums d := by
        simpa only [Fin.snoc_last] using
          (ih om.castSucc (Fin.last n) (Fin.snoc t prev) (by simpa only [Fin.snoc_castSucc] using hOm)).mp hPrev
      apply ext
      intro z
      rw [e] at hSucc
      exact (hSucc z).trans (H.2.1 d z).symm
    · intro e
      have inOmega : R (nums d) (t om) := by
        rw [hOm]
        exact (H.2.2 _).mpr ⟨d,rfl⟩
      refine ⟨nums d,inOmega,?_ ,?_⟩
      · exact (ih om.castSucc (Fin.last n) (Fin.snoc t (nums d))
          (by simpa only [Fin.snoc_castSucc] using hOm)).mpr (by simp only [Fin.snoc_last])
      · intro z
        rw [e]
        exact H.2.1 d z

/-- A bounded actual numeral read followed by the next instruction.
The unfold theorem gives the same finite assignment snoc that the
typed semantic transport uses, without a parameter graph premise. -/
def bindActualNumeralF {n : ℕ} (d : ℕ) (om : Fin n)
    (q : (Fin n→Fin (n+1))→Fin (n+1)→DeltaFormula (n+1)) : DeltaFormula n :=
  bExists om (fun up digit=>(isActualNumeralF d (up om) digit).and (q up digit))

theorem realize_bindActualNumeralF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (d : ℕ) {n : ℕ} (om : Fin n)
    (q : (Fin n→Fin (n+1))→Fin (n+1)→DeltaFormula (n+1))
    (t : Fin n→ℕ) (hOm : t om=omega) :
    (bindActualNumeralF d om q).realize (rawMem E) t ↔
      (q Fin.castSucc (Fin.last n)).realize (rawMem E) (Fin.snoc t (nums d)) := by
  simp only [bindActualNumeralF,realize_bExists,DeltaFormula.realize]
  have expose (a : ℕ) :
      (isActualNumeralF d om.castSucc (Fin.last n)).realize (rawMem E) (Fin.snoc t a) ↔ a=nums d := by
    simpa only [Fin.snoc_last] using
      realize_isActualNumeralF H ext d om.castSucc (Fin.last n) (Fin.snoc t a)
        (by simpa only [Fin.snoc_castSucc] using hOm)
  simp only [expose]
  constructor
  · rintro ⟨a,_,rfl,h⟩
    exact h
  · intro h
    refine ⟨nums d,?_ ,rfl,h⟩
    rw [hOm]
    exact (H.2.2 _).mpr ⟨d,rfl⟩

end InvariantsUniversality.GregoryFragment.DeltaFormula

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_isActualNumeralF
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_bindActualNumeralF
