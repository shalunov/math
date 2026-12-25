import IUGregoryNativeRawPairAndRunValueStock
import IUGregoryActualAnalyticOneRowAddressTemplate
import IUGregoryActualCanonicalOmegaStandard

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical
universe gammaBoundedD

def gammaFixedArm (T : ℕ→LiteralGammaAddressCommand) (i : ℕ) : Option ℕ :=
  match T i with
  | .fixed d => some d
  | .chooseRow _ _ _ => none

noncomputable def gammaPickArm (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (T : ℕ→LiteralGammaAddressCommand) (i : ℕ) : Option ℕ :=
  match T i with
  | .fixed _ => none
  | .chooseRow b _ _ => some ((onto b).choose)

def gammaYesArm (T : ℕ→LiteralGammaAddressCommand) (i : ℕ) : Option ℕ :=
  match T i with
  | .fixed _ => none
  | .chooseRow _ d _ => some d

def gammaNoArm (T : ℕ→LiteralGammaAddressCommand) (i : ℕ) : Option ℕ :=
  match T i with
  | .fixed _ => none
  | .chooseRow _ _ d => some d

/-- Exact member test of an actual partial graph, including all malformed
rows and absent keys. This is not just a read from an abstract function. -/
def ModelsGammaNumeralPartialGraph {D : Type gammaBoundedD} (R : D→D→Prop)
    (nums : ℕ→D) (graph : D) (arm : ℕ→Option ℕ) : Prop :=
  ∀ p,R p graph↔∃ i d,arm i=some d ∧ ModelsSetPair R p (nums i) (nums d)

structure ExactGammaNumeralAddressParameters {D : Type gammaBoundedD}
    (R : D→D→Prop) (nums : ℕ→D) (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (T : ℕ→LiteralGammaAddressCommand) (F : Set ForbiddenCylinder) (bank fixed pick yes no : D) : Prop where
  bankExact : ∀ i,R (nums i) bank↔e i∈F
  fixedExact : ModelsGammaNumeralPartialGraph R nums fixed (gammaFixedArm T)
  pickExact : ModelsGammaNumeralPartialGraph R nums pick (gammaPickArm e onto T)
  yesExact : ModelsGammaNumeralPartialGraph R nums yes (gammaYesArm T)
  noExact : ModelsGammaNumeralPartialGraph R nums no (gammaNoArm T)

theorem ModelsGammaNumeralPartialGraph.rawRead
    {D : Type gammaBoundedD} {R : D→D→Prop} {nums : ℕ→D} {graph : D} {arm : ℕ→Option ℕ}
    (P : ModelsGammaNumeralPartialGraph R nums graph arm) (inj : Injective nums)
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) (i d : ℕ) :
    RawRunValue R graph (nums i) (nums d) ↔ arm i=some d := by
  constructor
  · rintro ⟨p,mem,h⟩
    obtain ⟨j,b,read,h'⟩ := (P p).mp mem
    obtain ⟨u,v⟩ := h'.components_unique h
    rw [inj u,inj v] at read
    exact read
  · intro read
    obtain ⟨p,h⟩ := pair (nums i) (nums d)
    exact ⟨p,(P p).mpr ⟨i,d,read,h⟩,h⟩

namespace DeltaFormula

def gammaActualBankHit {n : ℕ} (omega bank pick i : Fin n) : DeltaFormula n :=
  bExists omega (fun up k=>(rawRunValue (up pick) (up i) k).and (.mem k (up bank)))

theorem realize_gammaActualBankHit
    {D : Type gammaBoundedD} (R : D→D→Prop) {n : ℕ} (t : Fin n→D)
    (omega bank pick i : Fin n) :
    (gammaActualBankHit omega bank pick i).realize R t ↔
      ∃ k,R k (t omega) ∧ RawRunValue R (t pick) (t i) k ∧ R k (t bank) := by
  simp only [gammaActualBankHit,realize_bExists,DeltaFormula.realize,realize_rawRunValue,
    Fin.snoc_castSucc,Fin.snoc_last]

def gammaActualSelectRow {n : ℕ}
    (omega bank fixed pick yes no row : Fin n) : DeltaFormula n :=
  bExists omega (fun up i=>bExists (up omega) (fun up' d=>
    let v := up'∘up
    let hit := gammaActualBankHit (v omega) (v bank) (v pick) (up' i)
    (actualPair (v row) (up' i) d).and
      ((rawRunValue (v fixed) (up' i) d).bOr
        ((hit.and (rawRunValue (v yes) (up' i) d)).bOr
          (hit.neg.and (rawRunValue (v no) (up' i) d))))))

theorem realize_gammaActualSelectRow
    {D : Type gammaBoundedD} (R : D→D→Prop) {n : ℕ} (t : Fin n→D)
    (omega bank fixed pick yes no row : Fin n) :
    (gammaActualSelectRow omega bank fixed pick yes no row).realize R t ↔
      ∃ i,R i (t omega) ∧ ∃ d,R d (t omega) ∧ ModelsSetPair R (t row) i d ∧
        (RawRunValue R (t fixed) i d ∨
          ((∃ k,R k (t omega) ∧ RawRunValue R (t pick) i k ∧ R k (t bank)) ∧
            RawRunValue R (t yes) i d) ∨
          ((¬∃ k,R k (t omega) ∧ RawRunValue R (t pick) i k ∧ R k (t bank)) ∧
            RawRunValue R (t no) i d)) := by
  simp only [gammaActualSelectRow,realize_bExists,DeltaFormula.realize,realize_actualPair,
    realize_bOr,realize_gammaActualBankHit,realize_rawRunValue,Function.comp_apply,
    Fin.snoc_castSucc,Fin.snoc_last]

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_gammaActualSelectRow
