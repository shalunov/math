import IUGregoryFullRawParserFragment
import IUGregoryActualOriginalWFTarskiConstruction
import IUGregoryCountableElementaryHulls

open Set Function
open scoped Classical

universe u
namespace InvariantsUniversality.GregoryFragment
namespace RawBank

/-- Start with enough carrier points to make both countable hulls
infinite, regardless of which sentence is later selected. Use
one actual extra point from the large model to get a proper pair. -/
theorem countably_infinite_proper_hulls {D : Type u} [Nonempty D]
    (P : SubformulaFragment) (R : RelationTape D) (hu : ¬ Countable D) :
    ∃ (S T : Set D) (_ : S⊆T),S≠T ∧ S.Countable ∧ T.Countable ∧
      Infinite S ∧ Infinite T ∧ P.elementaryIn R S ∧ P.elementaryIn R T := by
  have hI : Infinite D := by
    rcases finite_or_infinite D with h|h
    · exact (hu inferInstance).elim
    · exact h
  let : Infinite D := hI
  let seed := range (Infinite.natEmbedding D)
  obtain ⟨S,hS,cS,eS⟩ := countable_elementary_fragment_hull P R (S:=seed) (Set.countable_range _)
  have hSn : S≠univ := fun h=>hu (countable_univ_iff.mp (h ▸ cS))
  obtain ⟨d,hd⟩ := nonempty_compl.mpr hSn
  obtain ⟨T,hT,cT,eT⟩ := countable_elementary_fragment_hull P R (S:=insert d S) (cS.insert d)
  have inc : S⊆T := fun _ hx=>hT (Or.inr hx)
  have proper : S≠T := fun e=>hd (e.symm ▸ hT (Or.inl rfl))
  let toS (i : ℕ) : S := ⟨Infinite.natEmbedding D i,hS (mem_range_self i)⟩
  let toT (i : ℕ) : T := ⟨Infinite.natEmbedding D i,inc (toS i).property⟩
  exact ⟨S,T,inc,proper,cS,cT,
    Infinite.of_injective toS (fun _ _ e=>(Infinite.natEmbedding D).injective (congrArg Subtype.val e)),
    Infinite.of_injective toT (fun _ _ e=>(Infinite.natEmbedding D).injective (congrArg Subtype.val e)),eS,eT⟩

/-- Positive model-existence side. The existing total Tarski test
is satisfied by genuine proper countable hulls of the uncountable
model over the *entire* parser fragment of one actual HC code. -/
theorem positive_total_table_pair {D : Type u} {B : RawBank}
    (wf : WellFounded B.Depends) (nums : ℕ→ℕ) (root : ℕ)
    (R : RelationTape D) (hu : ¬Countable D)
    (hs : (B.formulaOfWF wf 0 (root+4)).realize (addressEqualityTape nums R) Fin.elim0) :
    ∃ (L U : RelationTape ℕ) (T V : RawTruth) (f : ℕ→ℕ),
      Injective f ∧ ¬Surjective f ∧
      B.validTruth (addressEqualityTape nums L) T ∧ B.validTruth (addressEqualityTape nums U) V ∧
      T.agrees V f ∧ T 0 (root+4) Fin.elim0=true := by
  have ne : Nonempty D := by
    by_contra h
    have inj : Injective (fun _ : D => (0 : ℕ)) := fun x _ _ => False.elim (h ⟨x⟩)
    exact hu inj.countable
  let : Nonempty D := ne
  let big : RelationTape D := addressEqualityTape nums R
  let P := B.allParsedSubformulaFragment wf
  obtain ⟨S,U,inc,proper,cS,cU,iS,iU,hS,hU⟩ := countably_infinite_proper_hulls P big hu
  let : Countable S := cS.to_subtype
  let : Countable U := cU.to_subtype
  let : Infinite S := iS
  let : Infinite U := iU
  obtain ⟨e⟩ : Nonempty (ℕ≃S) := nonempty_equiv_of_countable
  obtain ⟨g⟩ : Nonempty (ℕ≃U) := nonempty_equiv_of_countable
  let e' : ℕ↪D := e.toEmbedding.trans (Function.Embedding.subtype S)
  let g' : ℕ↪D := g.toEmbedding.trans (Function.Embedding.subtype U)
  let L : RelationTape ℕ := fun k l t=>R k l (e'∘t)
  let W : RelationTape ℕ := fun k l t=>R k l (g'∘t)
  let j (x : S) : U := ⟨x.val,inc x.property⟩
  let f := g.symm∘j∘e
  have ji : Injective j := fun x y hj=>Subtype.ext (congrArg (fun z : U=>z.val) hj)
  have fi : Injective f := g.symm.injective.comp (ji.comp e.injective)
  have fn : ¬Surjective f := by
    intro sf
    apply proper
    refine Subset.antisymm inc (fun x hx=>?_ )
    obtain ⟨i,hi⟩ := sf (g.symm ⟨x,hx⟩)
    have ex : (e i).val=x := by
      have eq := congrArg g hi
      exact congrArg Subtype.val (by simpa [f,Function.comp_apply] using eq)
    exact ex ▸ (e i).property
  have readL (k l : ℕ) (t : Fin k→ℕ) :
      addressEqualityTape nums L k l t ↔ (big.restrict S) k l (e∘t) :=
    addressEqualityTape_of_pullback nums R e' k l t
  have readU (k l : ℕ) (t : Fin k→ℕ) :
      addressEqualityTape nums W k l t ↔ (big.restrict U) k l (g∘t) :=
    addressEqualityTape_of_pullback nums R g' k l t
  have lower {n : ℕ} (p : Formula n) (hp : p∈P.formulas n) (t : Fin n→ℕ) :
      p.realize (addressEqualityTape nums L) t ↔ p.realize big (e'∘t) :=
    (p.realize_iff_of_surjective (addressEqualityTape nums L) (big.restrict S) e e.surjective
      (fun x y=>⟨congrArg e,fun h=>e.injective h⟩) readL t).trans (hS n p hp (e∘t))
  have upper {n : ℕ} (p : Formula n) (hp : p∈P.formulas n) (t : Fin n→ℕ) :
      p.realize (addressEqualityTape nums W) t ↔ p.realize big (g'∘t) :=
    (p.realize_iff_of_surjective (addressEqualityTape nums W) (big.restrict U) g g.surjective
      (fun x y=>⟨congrArg g,fun h=>g.injective h⟩) readU t).trans (hU n p hp (g∘t))
  let T := B.truthOfWF (addressEqualityTape nums L) wf
  let V := B.truthOfWF (addressEqualityTape nums W) wf
  have hT := B.truthOfWF_valid (addressEqualityTape nums L) wf
  have hV := B.truthOfWF_valid (addressEqualityTape nums W) wf
  refine ⟨L,W,T,V,f,fi,fn,hT,hV,?_,?_⟩
  · intro n i t
    let p := B.formulaOfWF wf n i
    have hp : p∈P.formulas n := mem_range_self i
    have et : g'∘(f∘t)=e'∘t := by
      funext i
      change (g (g.symm (j (e (t i))))).val=(e (t i)).val
      rw [g.apply_symm_apply]
    have h1 := (B.validTruth_correct _ T hT (B.formulaOfWF_codes wf n i) t).trans (lower p hp t)
    have h2 := (B.validTruth_correct _ V hV (B.formulaOfWF_codes wf n i) (f∘t)).trans (upper p hp (f∘t))
    rw [et] at h2
    have hh := h1.trans h2.symm
    cases a : T n i t <;> cases b : V n i (f∘t) <;> simp_all
  · let p := B.formulaOfWF wf 0 (root+4)
    have hp : p∈P.formulas 0 := mem_range_self _
    have hb := ((B.validTruth_correct _ T hT (B.formulaOfWF_codes wf 0 (root+4)) Fin.elim0).trans
      (lower p hp Fin.elim0)).mpr
    have eq : e'∘(Fin.elim0 : Fin 0→ℕ)=(Fin.elim0 : Fin 0→D) := Subsingleton.elim _ _
    exact hb (eq.symm ▸ hs)

end RawBank
end InvariantsUniversality.GregoryFragment
