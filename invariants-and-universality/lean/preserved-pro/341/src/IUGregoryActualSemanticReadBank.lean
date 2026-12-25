import IUGregoryAdmissibleWitnessCommitment
import IUGregoryActualDeltaBindPairStock
import IUGregoryActualDeltaRelabelSlotsStock
import IUGregoryActualTypedOriginalReadback
import IUGregoryActualCanonicalFormulaRepresentatives
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- A single actual Δ-bounded theory program in the normalized raw
admissible model. The width is checked by its real numeral slot.
The externally written theory is an exact semantic presentation of
these physical roots on every model and the same finite assignment;
one does not identify two arbitrary external child enumerations. -/
structure ActualOriginalAdmittedTheory {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ) (B : RawBank)
    (n : ℕ) (Γ : Set (Formula n)) where
  param : ℕ
  q : DeltaFormula 5
  width_exact : ∀ m p y z,q.realize (rawMem E) ![param,nums m,p,y,z] → m=n
  typedMarked : ∀ p y z,q.realize (rawMem E) ![param,nums n,p,y,z] →
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 p ∧
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (p+4)
  semantic : ∀ (D : Type u) (I : RelationTape D),
    (∀ v : Fin 2→D,I 2 (nums 0) v ↔ v 0=v 1) → ∀ t : Fin n→D,
    theoryRealizes Γ (originalAddressTape nums I) t ↔
      ∀ p y z,q.realize (rawMem E) ![param,nums n,p,y,z] →
        DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 0 p t true

namespace DeltaFormula

private def singletonActualTheoryF : DeltaFormula 5 :=
  bindActualPair 0 (fun up p width=>(DeltaFormula.equal (up 2) p).and
    (DeltaFormula.equal (up 1) width))

private theorem singletonActualTheoryF_exact {D : Type u} (R : D→D→Prop)
    (param width p y z node width' : D) (hPair : ModelsSetPair R param node width') :
    singletonActualTheoryF.realize R ![param,width,p,y,z] ↔ p=node ∧ width=width' := by
  have read : singletonActualTheoryF.realize R ![param,width,p,y,z] ↔
      ∃ n w,ModelsSetPair R param n w ∧ p=n ∧ width=w := by
    unfold singletonActualTheoryF
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro ss x rr ww
    simp [DeltaFormula.realize,Function.comp_apply]
  rw [read]
  constructor
  · rintro ⟨n,w,h,pn,mw⟩
    obtain ⟨e₁,e₂⟩ := h.components_unique hPair
    exact ⟨pn.trans e₁,mw.trans e₂⟩
  · intro h
    exact ⟨node,width',hPair,h⟩

private def unionActualTheoryF (q₁ q₂ : DeltaFormula 5) : DeltaFormula 5 :=
  bindActualPair 0 (fun up c₁ c₂=>
    (q₁.relabelSlots ![c₁,up 1,up 2,up 3,up 4]).bOr
      (q₂.relabelSlots ![c₂,up 1,up 2,up 3,up 4]))

private theorem relabel_five_exact {D : Type u} (R : D→D→Prop) {m : ℕ}
    (q : DeltaFormula 5) (a b c d e : Fin m) (t : Fin m→D) :
    (q.relabelSlots ![a,b,c,d,e]).realize R t ↔ q.realize R ![t a,t b,t c,t d,t e] := by
  rw [realize_relabelSlots]
  rw [show t ∘ (![a,b,c,d,e] : Fin 5→Fin m) = ![t a,t b,t c,t d,t e] by
    funext j
    fin_cases j <;> rfl]

private theorem unionActualTheoryF_exact {D : Type u} (R : D→D→Prop)
    (q₁ q₂ : DeltaFormula 5) (param width p y z c₁ c₂ : D)
    (hPair : ModelsSetPair R param c₁ c₂) :
    (unionActualTheoryF q₁ q₂).realize R ![param,width,p,y,z] ↔
      q₁.realize R ![c₁,width,p,y,z] ∨ q₂.realize R ![c₂,width,p,y,z] := by
  have read : (unionActualTheoryF q₁ q₂).realize R ![param,width,p,y,z] ↔
      ∃ a b,ModelsSetPair R param a b ∧
        (q₁.realize R ![a,width,p,y,z] ∨ q₂.realize R ![b,width,p,y,z]) := by
    unfold unionActualTheoryF
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro ss a rr b
    simp only [realize_bOr,relabel_five_exact,Function.comp_apply,
      Fin.snoc_castSucc,Fin.snoc_last] <;> rfl
  rw [read]
  constructor
  · rintro ⟨a,b,h,hq⟩
    obtain ⟨e₁,e₂⟩ := h.components_unique hPair
    simpa only [e₁,e₂] using hq
  · intro h
    exact ⟨c₁,c₂,hPair,h⟩

end DeltaFormula

namespace ActualOriginalAdmittedTheory

theorem singleton_exists {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega n p : ℕ}
    {B : RawBank} (H : OmegaStandard E nums omega)
    (pair : ∀ a b,∃ c,ModelsSetPair (rawMem E) c a b)
    (f : Formula n)
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 p)
    (marked : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (p+4))
    (truth : ∀ (D : Type u) (I : RelationTape D),
      (∀ v : Fin 2→D,I 2 (nums 0) v ↔ v 0=v 1) → ∀ t : Fin n→D,
      DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 0 p t true ↔
        f.realize (originalAddressTape nums I) t) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B n {f}) := by
  let R := rawMem E
  obtain ⟨param,hParam⟩ := pair p (nums n)
  let q := DeltaFormula.singletonActualTheoryF
  have exactQ (m a y z : ℕ) : q.realize R ![param,nums m,a,y,z] ↔ a=p ∧ nums m=nums n :=
    DeltaFormula.singletonActualTheoryF_exact R param (nums m) a y z p (nums n) hParam
  refine ⟨⟨param,q,?_ ,?_ ,?_⟩⟩
  · intro m a y z h
    exact H.nat_injective ((exactQ m a y z).mp h).2
  · intro a y z h
    obtain ⟨rfl,_⟩ := (exactQ n a y z).mp h
    exact ⟨typed,marked⟩
  · intro D I id t
    constructor
    · intro h a y z hq
      obtain ⟨rfl,_⟩ := (exactQ n a y z).mp hq
      exact (truth D I id t).mpr (h f (by simp))
    · intro h g hg
      have e : g=f := Set.mem_singleton_iff.mp hg
      subst g
      exact (truth D I id t).mp (h p 0 0 ((exactQ n p 0 0).mpr ⟨rfl,rfl⟩))

theorem union_exists {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {n : ℕ} {B : RawBank}
    {Γ Λ : Set (Formula n)}
    (A : ActualOriginalAdmittedTheory.{u} (E:=E) nums B n Γ)
    (F : ActualOriginalAdmittedTheory.{u} (E:=E) nums B n Λ)
    (pair : ∀ a b,∃ c,ModelsSetPair (rawMem E) c a b) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B n (Γ∪Λ)) := by
  let R := rawMem E
  obtain ⟨param,hParam⟩ := pair A.param F.param
  let q := DeltaFormula.unionActualTheoryF A.q F.q
  have exactQ (m p y z : ℕ) : q.realize R ![param,nums m,p,y,z] ↔
      A.q.realize R ![A.param,nums m,p,y,z] ∨ F.q.realize R ![F.param,nums m,p,y,z] :=
    DeltaFormula.unionActualTheoryF_exact R A.q F.q param (nums m) p y z A.param F.param hParam
  refine ⟨⟨param,q,?_ ,?_ ,?_⟩⟩
  · intro m p y z e
    exact ((exactQ m p y z).mp e).elim (A.width_exact m p y z) (F.width_exact m p y z)
  · intro p y z e
    exact ((exactQ n p y z).mp e).elim (A.typedMarked p y z) (F.typedMarked p y z)
  · intro D I id t
    constructor
    · intro h p y z e
      rcases (exactQ n p y z).mp e with e|e
      · exact (A.semantic D I id t).mp (fun f hf=>h f (Or.inl hf)) p y z e
      · exact (F.semantic D I id t).mp (fun f hf=>h f (Or.inr hf)) p y z e
    · intro h f hf
      rcases hf with hΓ|hΛ
      · exact (A.semantic D I id t).mpr
          (fun p y z e=>h p y z ((exactQ n p y z).mpr (Or.inl e))) f hΓ
      · exact (F.semantic D I id t).mpr
          (fun p y z e=>h p y z ((exactQ n p y z).mpr (Or.inr e))) f hΛ

/-- The fair scheduler can read every physical root in a fixed
original subformula fragment. On any external carrier the
resulting bank has exactly the original theory's meaning for
the very same assignment. -/
theorem semantic_read_bank
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary n : ℕ} {B : RawBank}
    {Γ : Set (Formula n)} (A : ActualOriginalAdmittedTheory.{u} (E:=E) nums B n Γ)
    (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (H : OmegaStandard E nums omega)
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2) :
    ∃ V : Set (Formula n),
      V ⊆ (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n ∧
      ∀ (D : Type u) (I : RelationTape D) (t : Fin n→D),
        theoryRealizes Γ I t ↔ theoryRealizes V I t := by
  let R := rawMem E
  let roots : Set ℕ := {p | ∃ y z,A.q.realize R ![A.param,nums n,p,y,z]}
  let V := B.markedSelectedFormula wf nums n '' roots
  refine ⟨V,?_,?_⟩
  · rintro f ⟨p,⟨y,z,hQ⟩,rfl⟩
    obtain ⟨typed,marked⟩ := A.typedMarked p y z hQ
    exact RawBank.originalMarkedSubformulaFragment_contains_selected wf parser
      H.nat_injective typed marked
  · intro D I t
    let raw := addressEqualityTape nums I
    have id : ∀ v : Fin 2→D,raw 2 (nums 0) v ↔ v 0=v 1 :=
      fun v=>addressEqualityTape_at nums H.nat_injective I 0 v
    have original : originalAddressTape nums raw=I := by
      funext k l v
      exact propext (addressEqualityTape_at nums H.nat_injective I (l+1) v)
    have stage := A.semantic D raw id t
    rw [original] at stage
    rw [stage]
    have rd (p y z : ℕ) (hQ : A.q.realize R ![A.param,nums n,p,y,z]) :
        DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n raw 0 p t true ↔
          (B.markedSelectedFormula wf nums n p).realize I t := by
      obtain ⟨typed,marked⟩ := A.typedMarked p y z hQ
      have read := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb typed marked raw id t
      rw [original] at read
      exact read
    constructor
    · intro h f hf
      obtain ⟨p,⟨y,z,hQ⟩,rfl⟩ := hf
      exact (rd p y z hQ).mp (h p y z hQ)
    · intro h p y z hQ
      exact (rd p y z hQ).mpr (h _ ⟨p,⟨y,z,hQ⟩,rfl⟩)

end ActualOriginalAdmittedTheory
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualOriginalAdmittedTheory.singleton_exists
#print axioms InvariantsUniversality.GregoryFragment.ActualOriginalAdmittedTheory.union_exists
#print axioms InvariantsUniversality.GregoryFragment.ActualOriginalAdmittedTheory.semantic_read_bank
