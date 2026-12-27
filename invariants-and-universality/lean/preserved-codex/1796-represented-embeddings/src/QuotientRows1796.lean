import PowerRows1796

/-! Realize a successful test, without a space parameter in the test.
The quotient map onto the rational space identifies exactly the
zero-distance pairs, including coincident formal sums. -/
noncomputable section
namespace IU1796.Selector
open Filter EastonBV IU1631 IU1794.Extension FixedCardinal FixedCardinal.SectionHost ClarksonHost
universe u v
variable {M : Hull.{u}} {G : Generic M C.{u}} {h : Closed M}
  {D : Type v} [NormedAddCommGroup D] [NormedSpace ℚ D] {a : Row.{u}} {p : ℝ}

def Form (h : Closed M) (G : Generic M C.{u}) (a : Row.{u})
    (π : carrier h →ₗ[ℚ] D) : Prop :=
  Function.Surjective π ∧ ∀ x : carrier h, Tracks G (a x.val) ‖π x‖

theorem code_of_form {π : carrier h →ₗ[ℚ] D} (r : Form h G a π) (law : Clarkson p D) :
    Code h G p a := by
  let f := Seminorm.of (𝕜 := ℚ) (fun x : carrier h => ‖π x‖)
    (fun x y => by rw [map_add]; exact norm_add_le _ _)
    (fun r x => by rw [map_smul,norm_smul])
  refine ⟨f,?_,r.2⟩
  intro x y
  change ‖π ((1/2 : ℚ) • (x+y))‖ ^ p + ‖π ((1/2 : ℚ) • (x-y))‖ ^ p ≤ _
  rw [map_smul,map_smul,map_add,map_sub]
  exact law _ _

theorem quotient_row (r : Code h G p a) :
    ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : NormedSpace ℚ D)
      (π : carrier h →ₗ[ℚ] D), Form h G a π ∧ Clarkson p D := by
  obtain ⟨f,hf,t⟩ := r
  let _ : SeminormedAddCommGroup (carrier h) :=
    f.toAddGroupSeminorm.toSeminormedAddCommGroup
  let _ : NormedSpace ℚ (carrier h) := ⟨fun q i => (map_smul_eq_mul f q i).le⟩
  let π : carrier h →ₗ[ℚ] SeparationQuotient (carrier h) :=
    { toFun := SeparationQuotient.mk
      map_add' := SeparationQuotient.mk_add
      map_smul' := SeparationQuotient.mk_smul }
  refine ⟨_,_,_,π,⟨SeparationQuotient.surjective_mk,?_⟩,?_⟩
  · intro x
    change Tracks G (a x.val) ‖SeparationQuotient.mk x‖
    rw [SeparationQuotient.norm_mk]
    exact t x
  · intro x y
    obtain ⟨v,rfl⟩ := SeparationQuotient.surjective_mk x
    obtain ⟨w,rfl⟩ := SeparationQuotient.surjective_mk y
    rw [← SeparationQuotient.mk_add,← SeparationQuotient.mk_sub,
      ← SeparationQuotient.mk_smul,← SeparationQuotient.mk_smul]
    simp only [SeparationQuotient.norm_mk]
    exact hf v w

def descriptor (a : Row.{u}) := Diagram.matrix fixedK_uncountable.le plusAt scaleAt
  (fun i => a (addr i))

def Presented (h : Closed M) (a : Row.{u}) (π : carrier h →ₗ[ℚ] D)
    (P : IU1796.Presentation G Label.{u} D) : Prop :=
  (∀ i, P.d i = π (labels h i)) ∧ Diagram.Describes fixedK_uncountable.le (descriptor a) P

theorem present :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Closed M,
    ∀ a : Row.{u}, Has M a → ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D]
      (π : carrier h →ₗ[ℚ] D), Form h G a π →
      ∃ P : IU1796.Presentation G Label.{u} D, Presented h a π P := by
  filter_upwards [arith.{u},diagonalS fun a : Row.{u} => has (fun i => a (addr i))]
    with M ar k G h a ha D _ _ π r
  obtain ⟨⟨m,x⟩,⟨n,y⟩⟩ := ar G h
  let P : IU1796.Presentation G Label.{u} D :=
    { d := π ∘ labels h
      onto := r.1.comp (labels h).surjective
      plus := plus h
      scale := scale h
      add_eq := fun i j => by
        simp only [Function.comp_apply,plus,Equiv.apply_symm_apply,map_add]
      smul_eq := fun q i => by
        simp only [Function.comp_apply,scale,Equiv.apply_symm_apply,map_smul]
      add_code := ⟨_,m,x⟩
      smul_code := ⟨_,n,y⟩
      norm_code := ⟨_,k _ ha,fun i q => r.2 (labels h i) q⟩ }
  refine ⟨P,fun i => rfl,?_,?_,?_⟩
  · intro i j l
    rw [In,descriptor,Diagram.read_matrix]
    exact x i j l
  · intro q i j
    rw [In,descriptor,Diagram.read_matrix]
    exact y q i j
  · intro i q
    rw [In,descriptor,Diagram.read_matrix]
    exact r.2 (labels h i) q

end IU1796.Selector
