import IUGregoryActualFreshMappedAtom
import IUGregoryActualUniformPhysicalRewriteFormation
import IUGregoryActualNumeralBind

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment.DeltaFormula

/-- When the parameter's actual pair is already designated, the
bounded read only needs to be proved for those two true
components, never for unrelated candidate values. -/
theorem realize_bindActualPair_of_known_exact {D : Type u} (R : D→D→Prop)
    {n : ℕ} (p : Fin n)
    (read : (Fin n→Fin (n+4))→Fin (n+4)→Fin (n+4)→DeltaFormula (n+4))
    (t : Fin n→D) {a b : D} (found : ModelsSetPair R (t p) a b) (Q : Prop)
    (exactRead : ∀ s r,
      (read (fun j=>j.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+3))).realize R
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc t s) a) r) b) ↔ Q) :
    (bindActualPair p read).realize R t ↔ Q := by
  rw [realize_bindActualPair_chained]
  constructor
  · rintro ⟨s,_,a',_,r,_,b',_,hPair,hR⟩
    obtain ⟨ea,eb⟩ := found.components_unique hPair
    subst a'
    subst b'
    exact (exactRead s r).mp hR
  · intro h
    obtain ⟨s,r,hs,hr,hP⟩ := found
    exact ⟨s,(hP s).mpr (Or.inl rfl),a,(hs a).mpr rfl,r,(hP r).mpr (Or.inr rfl),
      b,(hr b).mpr (Or.inr rfl),⟨s,r,hs,hr,hP⟩,(exactRead s r).mpr h⟩

def freshMappedSyntaxBodyF {n : ℕ} (omega map x c g y w : Fin n) : DeltaFormula n :=
  (bindActualNumeralF 0 omega (fun up atom=>
    (bAll (up c) (fun _ a=>(DeltaFormula.equal a a).neg)).and
      (rawMappedAtomF atom (up map) (up x) (up y) (up w)))).bOr
  ((bindActualNumeralF 1 omega (fun up neg=>unaryRewriteF neg (up x) (up c) (up g) (up y) (up w))).bOr
  ((bindActualNumeralF 2 omega (fun up binder=>unaryRewriteF binder (up x) (up c) (up g) (up y) (up w))).bOr
  (bindActualNumeralF 3 omega (fun up tag=>conjunctionRewriteF tag (up x) (up c) (up g) (up y) (up w)))))

theorem realize_freshMappedSyntaxBodyF
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    {n : ℕ} (om map x c g y w : Fin n) (t : Fin n→ℕ) (hOm : t om=omega) :
    (freshMappedSyntaxBodyF om map x c g y w).realize (rawMem E) t ↔
      RawPhysicalSyntaxRewriteStep (rawMem E) (nums 1) (nums 2) (nums 3)
        (RawMappedAtom (rawMem E) (nums 0) (t map)) (t x) (t c) (t g) (t y) (t w) := by
  unfold freshMappedSyntaxBodyF RawPhysicalSyntaxRewriteStep
  simp only [realize_bOr]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · rw [realize_bindActualNumeralF H ext 0 om _ t hOm]
    simp [DeltaFormula.realize,realize_bAll,realize_rawMappedAtomF]
  · rw [realize_bindActualNumeralF H ext 1 om _ t hOm,realize_unaryRewriteF]
    simp only [Fin.snoc_last,Fin.snoc_castSucc]
  · rw [realize_bindActualNumeralF H ext 2 om _ t hOm,realize_unaryRewriteF]
    simp only [Fin.snoc_last,Fin.snoc_castSucc]
  · rw [realize_bindActualNumeralF H ext 3 om _ t hOm,realize_conjunctionRewriteF]
    simp only [Fin.snoc_last,Fin.snoc_castSucc]

/-- A genuine bounded instruction with one actual parameter pair
(omega, absolute slot map). Recursive argument keys remain raw
formula addresses because the atom map does not depend on depth. -/
def freshMappedSyntaxInstructionF : DeltaFormula 6 :=
  bindActualPair 0 (fun up omega map=>freshMappedSyntaxBodyF omega map (up 1) (up 2) (up 3) (up 4) (up 5))

theorem realize_freshMappedSyntaxInstructionF
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega param map : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (hParam : ModelsSetPair (rawMem E) param omega map) (x c g y w : ℕ) :
    freshMappedSyntaxInstructionF.realize (rawMem E) ![param,x,c,g,y,w] ↔
      RawPhysicalSyntaxRewriteStep (rawMem E) (nums 1) (nums 2) (nums 3)
        (RawMappedAtom (rawMem E) (nums 0) map) x c g y w := by
  unfold freshMappedSyntaxInstructionF
  refine realize_bindActualPair_of_known_exact (rawMem E) _ _ _ hParam _ ?_
  intro ss rr
  exact realize_freshMappedSyntaxBodyF H ext _ _ _ _ _ _ _ _ rfl

end InvariantsUniversality.GregoryFragment.DeltaFormula

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_freshMappedSyntaxInstructionF
