import IUActualSurvivalDirect

/-! Reading the original Bank.Test type directly in the signed set.
The expressions may use any of the named ordinals up to and including
the specified bound. The finite support is extracted from the terms.
Both signs are literal entries tested in one bounded diagram. -/
noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

open CutTemplate Inner
open scoped Ordinal

variable {M N x s B : ZFSet.{u}} {θ a b c γ : Ordinal.{u}} {C : ZFSet.{u} → Prop}

open IndiscernibleTerms
open Silver (Align Fits Code)

variable {m n : ℕ} {A X : ZFSet.{u}}

/-- A finite graph translation of a tuple of terms, with no enumeration
assumption on the set of constant names. Empty supports are allowed. -/
theorem finite_query {L : Language.{u,u}} [L.Structure ↥X] (G : FunctionGraphs L X A)
    {I : Type u} (t : Fin m → L.Term I) (φ : language.Formula (Fin m)) :
    ∃ k : ℕ, ∃ (g : Fin k → I) (ψ : language.Formula (Fin k)), ∀ v : I → ↥X,
      @Formula.Realize language _ (structureOn A X) _ ψ (v ∘ g) ↔
      @Formula.Realize language _ (structureOn A X) _ φ (fun i => (t i).realize v) := by
  classical
  let := structureOn A X
  let J := Σ i, ↥(t i).varFinset
  let e := Fintype.equivFin J
  let k := Fintype.card J
  let g (i : Fin k) : I := (e.symm i).snd.val
  let ρ (i : Fin m) (x : (t i).varFinset) : Fin k := e ⟨i,x⟩
  let u (i) := (t i).restrictVar (ρ i)
  have read (i) (v : I → ↥X) : (u i).realize (v ∘ g) = (t i).realize v := by
    apply Term.realize_restrictVar
    intro j
    change v (e.symm (e ⟨i,j⟩)).snd.val = v j.val
    rw [e.symm_apply_apply]
  choose q hq using fun i => G.graph (u i) (J := Fin k ⊕ Fin m) Sum.inl (.inr i)
  refine ⟨k,g,(Formula.iInf q ⊓ φ.relabel Sum.inr).iExs (Fin m),fun v => ?_⟩
  simp only [Formula.realize_iExs,Formula.realize_inf,Formula.realize_iInf,hq,
    Formula.realize_relabel,Sum.elim_comp_inl,Sum.elim_comp_inr,Sum.elim_inr,read]
  exact ⟨fun ⟨w,h,t⟩ => funext h ▸ t,fun t => ⟨_,fun _ => rfl,t⟩⟩

namespace Certificate
variable (p : Certificate M θ x s)

/-- A true ordinal name, strictly before every moving slot. -/
def ordinalName (hγ : γ < p.c) (i : (γ+1).ToType) : levels x p.c :=
  ⟨_,(observed.toZFSet_mem_iff _).mpr
    ((Order.lt_succ_iff.mp i.toOrd.prop).trans_lt hγ)⟩

def arguments (hγ : γ < p.c) (e : Fin n → Ordinal.{u})
    (he : ∀ i, p.C (e i).toZFSet) : Fin n ⊕ (γ+1).ToType → ↥(levels x θ) :=
  Sum.elim (fun i => ⟨_,p.decoded.mem _ (he i)⟩)
    (inclusion (p.decoded.2.2 p.c p.reps.1).1.choose ∘ p.ordinalName hγ)

theorem name_read (hγ : γ < p.c) (e : Fin n → Ordinal.{u})
    (he : ∀ i, p.C (e i).toZFSet) (i : (γ+1).ToType) :
    (p.arguments hγ e he (.inr i)).val = (i : Ordinal).toZFSet ∧ (i : Ordinal) < p.c :=
  ⟨rfl,(Order.lt_succ_iff.mp i.toOrd.prop).trans_lt hγ⟩

theorem representative (hγ : γ < p.c) (g : Fin m → Fin n ⊕ (γ+1).ToType) :
    ∃ v : Fin m → ↥(levels x p.b), Fits (levels x p.c) p.R v ∧
      ∀ (e : Fin n → Ordinal.{u}) (_ : StrictMono e) (_ : ∀ i, p.c ≤ e i)
        (he : ∀ i, p.C (e i).toZFSet),
        Align p.C (levels x p.c) (Subtype.val ∘ v)
          (Subtype.val ∘ (p.arguments hγ e he ∘ g)) := by
  obtain ⟨r,h0,inc,q⟩ := p.decoded.rep_sequence p.reps
  have cb : p.c < p.b := h0 ▸ (q 0).2.2
  let u : Fin n ⊕ (γ+1).ToType → ↥(levels x p.b) :=
    Sum.elim (fun i => ⟨_,(observed.toZFSet_mem_iff x).mpr (q i.val).2.2⟩)
      (inclusion (observed.monotone x cb.le) ∘ p.ordinalName hγ)
  have l (i : Fin n) : (r i.val).toZFSet ∉ levels x p.c := by
    rw [observed.toZFSet_mem_iff,←h0]
    exact not_lt_of_ge (inc.monotone (Nat.zero_le _))
  have name (i : (γ+1).ToType) : (u (.inr i)).val ∈ levels x p.c :=
    (p.ordinalName hγ i).prop
  refine ⟨u ∘ g,fun i => ?_,fun e mono above he => ⟨fun i => ?_,?_⟩⟩
  · change (u (g i)).val ∈ _ ∨ (u (g i)).val ∈ _
    cases g i with
    | inl j => exact .inr (q j.val).1
    | inr j => exact .inl (name j)
  · simp only [Function.comp_apply]
    cases g i with
    | inr j => exact .inl ⟨name j,rfl⟩
    | inl j =>
      exact .inr ⟨l j,fun h => (above j).not_gt ((observed.toZFSet_mem_iff x).mp h),
        (q j.val).2.1,he j⟩
  · intro i j hi hj
    simp only [Function.comp_apply] at hi hj ⊢
    cases ei : g i with
    | inr k => exact (hi (ei.symm ▸ name k)).elim
    | inl k =>
      cases ej : g j with
      | inr t => exact (hj (ej.symm ▸ name t)).elim
      | inl t =>
        change (r k.val).toZFSet ∈ (r t.val).toZFSet ↔ (e k).toZFSet ∈ (e t).toZFSet
        rw [Ordinal.toZFSet_mem_toZFSet_iff,Ordinal.toZFSet_mem_toZFSet_iff,
          inc.lt_iff_lt,mono.lt_iff_lt]
        rfl

def testAt (F : Selectors x (levels x θ)) (hγ : γ < p.c)
    (t : Bank.Test skolemLanguage.{u} (γ+1).ToType)
    (e : Fin t.1 → Ordinal.{u}) (he : ∀ i, p.C (e i).toZFSet) :=
  letI := F.interpret
  @Formula.Realize language _ (structureOn x (levels x θ)) _ t.2.2.1
    (fun i => (t.2.2.2 i).realize (p.arguments hγ e he))

/-- One pair of signed queries in the original diagram works at every
increasing realization of a test, with arbitrary repetitions inside terms. -/
theorem signed_test (F : Selectors x (levels x θ)) (hγ : γ < p.c)
    (t : Bank.Test skolemLanguage.{u} (γ+1).ToType) :
    ∃ k : ℕ, ∃ (ψ : language.Formula (Fin k)) (v : Fin k → ↥(levels x p.b)),
      Fits (levels x p.c) p.R v ∧
      (Code ψ.not v ∈ s ↔ Code ψ v ∉ s) ∧
      ∀ (e : Fin t.1 → Ordinal.{u}) (_ : StrictMono e) (_ : ∀ i, p.c ≤ e i)
        (he : ∀ i, p.C (e i).toZFSet),
        (Code ψ v ∈ s ↔ p.testAt F hγ t e he) ∧
        (Code ψ.not v ∈ s ↔ ¬ p.testAt F hγ t e he) := by
  let := F.interpret
  obtain ⟨k,g,ψ,q⟩ := finite_query F.graphs t.2.2.2 t.2.2.1
  obtain ⟨v,hv,r⟩ := p.representative hγ g
  have neg : Code ψ.not v ∈ s ↔ Code ψ v ∉ s := by
    have h := Silver.diagram_neg x _ _ _ ψ v hv
    rw [←p.signed] at h
    exact h
  refine ⟨k,ψ,v,hv,neg,fun e mono high he => ?_⟩
  have z := (p.decoded.diagram_transfer p.reps ψ v _ hv (r e mono high he)).trans
    (q (p.arguments hγ e he))
  rw [←p.signed] at z
  exact ⟨z,neg.trans (not_congr z)⟩

end Certificate

end IU.CardinalFoundation.Survival
