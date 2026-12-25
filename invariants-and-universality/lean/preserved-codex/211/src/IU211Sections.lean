import IU211Rowcore

/-! Checking the domain conventions in Least-Supports.tex, lines 19–32.
Here the typical enumeration can be defined just on a subtype, and the filler
ranges literally over the product indexed by the complementary rows. -/
open Set Function Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Topology Classical
noncomputable section
namespace InvariantsUniversality.RowCore
open InvariantsUniversality.RowPermutation

variable {L : Filter Ω} {A : Family} {X : Set Ω}

def encode : Unit ⊕ C → C := Sum.elim (fun _ => missing) tag

lemma extend_bits (f : X → C) (m : Measurable f) :
    ∃ g : Ω → C, Measurable g ∧ ∀ x : X, g x = f x := by
  have tests (i : ℕ) : ∃ U : Set Ω, MeasurableSet U ∧
      Subtype.val ⁻¹' U = {x : X | f x i = true} :=
    MeasurableSpace.measurableSet_comap.mp (measurableSet_eq_fun (m.eval (a := i)) measurable_const)
  choose U u h using tests
  refine ⟨fun x i => if x ∈ U i then true else false,
    .of_eval fun i => Measurable.ite (u i) measurable_const measurable_const,?_⟩
  intro x
  funext i
  have e : x.val ∈ U i ↔ f x i = true :=
    Set.ext_iff.mp (h i) x
  simp [e]

/-- Borel enumeration just on a typical domain, with an honest disjoint missing symbol.
No Borel or invariance condition on the domain is used. -/
theorem listed_of_subtype (c : ∀ x, (A x).Countable) (h : X ∈ L)
    (e : ℕ → X → Unit ⊕ C) (m : ∀ n, Measurable (e n))
    (covers : ∀ (x : X) v, v ∈ A x ↔ ∃ n, e n x = Sum.inr v) : Listed L A := by
  have me : Measurable encode := measurable_const.sumElim tag_m
  choose g mg eq using fun n => extend_bits (encode ∘ e n) (me.comp (m n))
  let k : Bank := fun n => Nat.casesOn n (fun _ => missing) g
  refine ⟨c,k,?_,?_⟩
  · rintro (_|n)
    · exact measurable_const
    · exact mg n
  filter_upwards [h] with y hy
  let x : X := ⟨y,hy⟩
  ext w
  constructor
  · rintro ⟨(_|n),rfl⟩
    · exact Or.inl rfl
    change g n x ∈ padded A x
    rw [eq n x,comp_apply]
    cases a : e n x with
    | inl => exact Or.inl rfl
    | inr v => exact tag_mem.mpr ((covers x v).mpr ⟨n,a⟩)
  · rintro (rfl|⟨v,hv,rfl⟩)
    · exact ⟨0,rfl⟩
    · obtain ⟨n,hn⟩ := (covers x v).mp hv
      exact ⟨n+1,show g n x = tag v by rw [eq n x,comp_apply,hn]; rfl⟩

abbrev Rows (S : Set ℕ) := S → C
abbrev rowsLaw (S : Set ℕ) : Measure (Rows S) := Measure.infinitePi (fun _ : S => rowLaw)

def rowSplit (S : Set ℕ) : Ω ≃ₜ Rows S × Rows Sᶜ :=
  Homeomorph.piEquivPiSubtypeProd (· ∈ S) (fun _ => C)

lemma split_mix (S : Set ℕ) (x y : Ω) :
    (rowSplit S).symm (S.domRestrict x,Sᶜ.domRestrict y) = mix S x y := by
  apply (rowSplit S).injective
  rw [Homeomorph.apply_symm_apply]
  apply Prod.ext
  · funext i
    change x i = mix S x y i
    simp [mix,i.property]
  · funext i
    change y i = mix S x y i
    have n : i.val ∉ S := i.property
    simp [mix,n]

theorem split_independent (S : Set ℕ) :
    MeasurePreserving (rowSplit S) μ ((rowsLaw S).prod (rowsLaw Sᶜ)) := by
  have m (T : Set ℕ) : Measurable (T.domRestrict (π := fun _ => C)) :=
    .of_eval fun _ => measurable_pi_apply _
  have ind := independent (s := S) (t := Sᶜ) disjoint_compl_right
    (m S) (m Sᶜ) S.dependsOn_domRestrict Sᶜ.dependsOn_domRestrict
  have law (T : Set ℕ) : μ.map T.domRestrict = rowsLaw T :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => rowLaw)
      (Subtype.val_injective (p := (· ∈ T)))
  have e := ind.map_prod_eq_prod_map_map (m S).aemeasurable (m Sᶜ).aemeasurable
  rw [law,law] at e
  exact ⟨(rowSplit S).measurable,e⟩

lemma prob_complement (S : Set ℕ) (p : Rows Sᶜ → Prop) :
    (∀ᵐ y ∂μ, p (Sᶜ.domRestrict y)) ↔ ∀ᵐ w ∂rowsLaw Sᶜ, p w := by
  constructor
  · intro h
    have q := (split_independent S).symm (rowSplit S).toMeasurableEquiv
    have e : ∀ᵐ z ∂(rowsLaw S).prod (rowsLaw Sᶜ), p ((rowSplit S) ((rowSplit S).symm z)).2 :=
      q.quasiMeasurePreserving.ae h
    simp only [Homeomorph.apply_symm_apply] at e
    exact (Measure.ae_ae_of_ae_prod e).exists.choose_spec
  · intro h
    exact (split_independent S).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae h)

lemma cat_complement (S : Set ℕ) (p : Rows Sᶜ → Prop) :
    (∀ᶠ y in residual Ω, p (Sᶜ.domRestrict y)) ↔ ∀ᶠ w in residual (Rows Sᶜ), p w := by
  have h : (∀ᶠ y in residual Ω, p (Sᶜ.domRestrict y)) ↔
      ∀ᶠ z in residual (Rows S × Rows Sᶜ), p z.2 := by
    rw [← (rowSplit S).residual_map_eq]
    rfl
  rw [h]
  constructor
  · intro e
    have k : ∀ᶠ _ in residual (Rows S), ∀ᶠ w in residual (Rows Sᶜ), p w :=
      TauCeti.curry_le_residual e
    exact (dense_of_mem_residual (s := {_x : Rows S | ∀ᶠ w in residual (Rows Sᶜ), p w})
      k).nonempty.choose_spec
  · exact fun e => (tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd).eventually e

def literal (S : Set ℕ) (A : Family) (M : Filter (Rows Sᶜ)) (u : Rows S) :=
  {v | ∀ᶠ w in M, v ∈ A ((rowSplit S).symm (u,w))}

theorem prob_literal (S : Set ℕ) (A : Family) (x : Ω) :
    sectionList (ae μ) A S x = literal S A (ae (rowsLaw Sᶜ)) (S.domRestrict x) := by
  ext v
  simpa only [sectionList,literal,mem_ofPred_eq,split_mix] using
    prob_complement S (fun w => v ∈ A ((rowSplit S).symm (S.domRestrict x,w)))

theorem cat_literal (S : Set ℕ) (A : Family) (x : Ω) :
    sectionList (residual Ω) A S x = literal S A (residual (Rows Sᶜ)) (S.domRestrict x) := by
  ext v
  simpa only [sectionList,literal,mem_ofPred_eq,split_mix] using
    cat_complement S (fun w => v ∈ A ((rowSplit S).symm (S.domRestrict x,w)))

/-- Choices of Borel versions for every index and every head, with the
identities, differences and least-support agreement on the same typical set. -/
theorem Rowcore.simultaneous {ι : Type*} [Countable ι] [CountableInterFilter L]
    {Q : Set (Set ℕ)} {D : ι → Family} (r : Rowcore L Q D) :
    ∃ (b : ι → heads Q → Bank) (d : ι → Window → Bank),
      (∀ i S n, Measurable (b i S n) ∧ DependsOn (b i S n) S.val) ∧
      (∀ i F n, Measurable (d i F n) ∧ DependsOn (d i F n) (F : Set ℕ)) ∧
      ∀ᶠ x in L, (∀ i, Splits L Q (D i) x) ∧ (∀ i j, Agree L Q (D i) (D j) x) ∧
        (∀ i S, range (fun n => b i S n x) = padded (sectionList L (D i) S.val) x) ∧
        (∀ i F, range (fun n => d i F n x) = padded (piece L (D i) F) x) := by
  choose b mb hb using r.borel
  choose d md hd using r.differences
  refine ⟨b,d,mb,md,?_⟩
  filter_upwards [r.typical,eventually_countable_forall.mpr hb,
    eventually_countable_forall.mpr (fun i => eventually_countable_forall.mpr (hd i))]
    with x h e f
  exact ⟨h.1,h.2.1,e,f⟩

end InvariantsUniversality.RowCore
