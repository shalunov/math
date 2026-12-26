import IU491Haar

/-! Lemma 4.9.1, Free bits in every column (prime.tex, jp:cube). -/
namespace InvariantsUniversality.JPCube
open JP491EffectiveSeparation

/-- In particular, computable numbered columns give the recursive equivalence relation. -/
theorem recursiveColumns_of_computable {col : ℕ → ℕ} (h : Computable col) :
    RecursiveColumns col := by
  exact Computable.computablePred
    (Primrec.eq.decide.to_comp.comp (h.comp Computable.fst) (h.comp Computable.snd))

/-- Both largeness hypotheses give cubes. With lightface input and recursive
columns the whole partial assignment, including the free mask, is lightface. -/
theorem printed_free_bits_4_9_1 {J : Type*} [Countable J] {col : ℕ → J}
    (hc : ColumnInfinite col) {A : Set Cantor} :
    (MeasurableSet A →
      ((¬IsMeagre A → ∃ a F, LocalFree col F ∧ cube a F ⊆ A) ∧
       (0 < fairHaar A → ∃ a F, LocalFree col F ∧ cube a F ⊆ A))) ∧
    (LightfaceDelta11 A → RecursiveColumns col →
      ((¬IsMeagre A → ∃ a F, LocalFree col F ∧ cube a F ⊆ A ∧ Hyperarithmetic (assignment a F)) ∧
       (0 < fairHaar A → ∃ a F, LocalFree col F ∧ cube a F ⊆ A ∧
         Hyperarithmetic (assignment a F)))) := by
  constructor
  · intro hA
    exact ⟨exists_cube_of_nonmeagre hc hA, exists_cube_of_pos_haar hc hA⟩
  · rintro ⟨P,N,cp,cn,hp,hn,hP,hN⟩ hr
    obtain ⟨cc,h,e⟩ := complementary_code P N cp cn hp hn (hN.trans (congrArg (·ᶜ) hP.symm))
    rw [← e.trans hP]
    exact ⟨Effective.Category.effective h cc hc hr, Effective.Haar.effective h cc hc hr⟩

end InvariantsUniversality.JPCube
