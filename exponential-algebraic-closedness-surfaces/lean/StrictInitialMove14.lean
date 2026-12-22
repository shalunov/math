module
public import StrictInitialEscape14

@[expose] public section
noncomputable section
open Set Cardinal Algebra MvPolynomial
namespace EAC.ResultI.StrictInitial
variable {n : ℕ} {K : Type} [Field K] [IsAlgClosed K] [Algebra ℂ K]

/-- Strengthen the old `move_pair` by choosing the two source scalars
*before* the pair of independent target values. Thus one source coordinate
remains literally fixed over all translated target pairs. -/
theorem fixed_pair (D : Set ℂ) (hD : D.Countable) :
    ∃ c : Fin 2 → ℂ, ∀ a : Fin 2 → K, AlgebraicIndependent ℂ a →
      ∃ e : ℂ →+* K, (∀ d ∈ D, e d = algebraMap ℂ K d) ∧ ∀ i, e (c i) = a i := by
  classical
  let B := Subfield.closure D
  have hB : #B ≤ ℵ₀ := (Subfield.cardinalMk_closure_le_max D).trans
    (max_le (mk_le_aleph0_iff.mpr hD.to_subtype) le_rfl)
  have := Complex.ofReal_injective.uncountable
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis B ℂ
  have ht := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hT hB aleph0_lt_mk
  obtain ⟨b⟩ : Nonempty (T ≃ Fin 2 ⊕ T) := by
    rw [← Cardinal.eq, mk_sum, lift_id, lift_id, Cardinal.add_eq_right]
    · rw [← ht]; exact aleph0_lt_mk.le
    · rw [← ht]; exact mk_le_aleph0.trans aleph0_lt_mk.le
  let A := Algebra.adjoin B (range ((↑) : T → ℂ))
  let c := fun i : Fin 2 => algebraMap A ℂ (hT.1.aevalEquiv (X (b.symm (.inl i))))
  refine ⟨c,?_⟩
  intro a ha
  let L := Algebra.adjoin ℂ (range a)
  let r : Fin 2 → L := fun i => ⟨a i, Algebra.subset_adjoin (mem_range_self i)⟩
  let y := Sum.elim r (fun j : T => algebraMap ℂ L j)
  let w := y ∘ b
  have hw : AlgebraicIndependent B w := by
    apply AlgebraicIndependent.comp _ _ b.injective
    refine hT.1.sumElim_comp (S := ℂ) ?_
    exact AlgebraicIndependent.of_comp L.val ha
  let φ : A →ₐ[B] L := (aeval w).comp hT.1.aevalEquiv.symm.toAlgHom
  have hin : Function.Injective φ :=
    (algebraicIndependent_iff_injective_aeval.mp hw).comp hT.1.aevalEquiv.symm.injective
  obtain ⟨e,he,_⟩ := extend_to_complex (A := A) (L := L) (K := K) φ.toRingHom
    (show Function.Injective φ.toRingHom from hin) (show Function.Injective (algebraMap L K) from Subtype.val_injective)
    (show Module.IsTorsionFree A ℂ from Module.isTorsionFree_iff_algebraMap_injective.mpr
      (show Function.Injective ((↑) : A → ℂ) from Subtype.val_injective)) hT.isAlgebraic
  refine ⟨e,?_,?_⟩
  · intro d hd
    let v : B := ⟨d,Subfield.subset_closure hd⟩
    exact (he (algebraMap B A v)).trans (congrArg ((↑) : L → K) (φ.commutes v))
  · intro i
    apply (he _).trans
    change (aeval w (hT.1.aevalEquiv.symm (hT.1.aevalEquiv (X (b.symm (.inl i)))))).val = _
    rw [AlgEquiv.symm_apply_apply,aeval_X]
    simp [w,y,r]

variable {V : Set (Point n)} {q : (Point n → ℂ) →ₐ[ℂ] K}

private def powers (n a : ℕ) : Row n := fun i => (a : ℤ)^i.val

private theorem lin_powers (a : ℕ) (x : Vec n) : lin (powers n a) x = weight (a : ℂ) x := by
  simp [powers,lin,weight]

private theorem field_row (s : Surface V) (hq : Generic V q) (a : ℕ) :
    Transcendental ℂ (values q (row (powers n a))) := by
  obtain ⟨u,_⟩ := s.2.2.1
  have hn : 2 ≤ n := by simpa using Fintype.card_le_of_injective u u.injective
  have non : powers n a ≠ 0 := by
    intro e
    have := congrFun e (⟨0,by omega⟩ : Fin n)
    simp [powers] at this
  let A : Rows 1 n := fun _ => powers n a
  have h := single_independence s.1.1 hq A (.inl 0)
    (fun c => (s.1.2.2.1 (powers n a) non c).1)
  exact algebraicIndependent_unique_type_iff.mp h

private theorem free_coordinate (s : Surface V) (hq : Generic V q) (u : K) :
    ∃ j : Fin n, Transcendental (line u) (values q (raw (.inl j))) := by
  classical
  by_contra! hl
  obtain ⟨b,hb,hsub,_⟩ := base_pair s hq
  let M := geom K
  have hsmall : ran q Prod.fst ⊆ M.closure (range (fun _ : Unit => u)) := by
    change ran q Prod.fst ⊆ (AlgebraicIndependent.matroid ℂ K).closure _
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨j,rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (not_not.mp (hl j))
  have hI : M.Indep (range b) := hb.to_subtype_range
  have hh := hI.cardinalMk_le_cRk_of_subset (hsub.trans hsmall)
  rw [M.cRk_closure, mk_range_eq _ hb.injective] at hh
  have e := hh.trans ((M.cRk_le_cardinalMk _).trans (mk_range_le (f := fun _ : Unit => u)))
  simp at e

omit [IsAlgClosed K] in
private theorem translated {u v : K} (hu : Transcendental ℂ u)
    (hv : Transcendental (line u) v) (m : ℕ) :
    AlgebraicIndependent ℂ (![u,v-(m:K)] : Fin 2 → K) := by
  have hm : IsAlgebraic (line u) (m : K) := by
    simpa only [map_natCast] using (isAlgebraic_algebraMap (A := K) (m : line u))
  have ht : Transcendental (line u) (v - (m : K)) := fun hh =>
    hv (by simpa only [sub_add_cancel] using hh.add hm)
  let r : Unit → K := fun _ => u
  have hr : AlgebraicIndependent ℂ r := algebraicIndependent_unique_type_iff.mpr hu
  have ho := AlgebraicIndependent.option_iff.mpr (And.intro hr ht)
  let k : Fin 2 → Option Unit := ![some (),none]
  have hk : Function.Injective k := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [k]
  convert ho.comp k hk using 1
  funext i
  fin_cases i <;> rfl


/-- Each integral pencil on a surface has a single (not moving with the
requested bound) affine slice containing unbounded additive points. -/
theorem pencil_unbounded (s : Surface V) (a : ℕ) :
    ∃ b : ℂ, ∀ R : ℝ, ∃ p ∈ V, R < ‖p.1‖ ∧ weight (a : ℂ) p.1 = b := by
  classical
  apply with_generic s.1.2.1
  intro L _ _ _ q hq
  let i₀ := row (powers n a)
  let u := values q i₀
  have hu : Transcendental ℂ u := field_row s hq a
  obtain ⟨j,hj⟩ := free_coordinate s hq u
  let i₁ := raw (.inl j)
  let v := values q i₁
  obtain ⟨D,hD,record⟩ := record_equations hq signals
  obtain ⟨c,move⟩ := fixed_pair (K := L) D hD
  refine ⟨c 0,?_⟩
  intro R
  obtain ⟨m,hm⟩ := exists_nat_gt (R + ‖c 1‖)
  obtain ⟨e,hfix,he⟩ := move _ (translated hu hj m)
  have hAgree : Agree signals V (values q) e := record e hfix
  obtain ⟨p,hp⟩ := (specialized_irred s.1.1 hAgree).1
  have point {i : Signals n} {w : ℂ} (hh : e w = values q i) : signals p i = w := by
    have hz := hp.2 (MvPolynomial.X i - C w) (by simp only [map_sub,eval₂Hom_X',eval₂Hom_C,hh,sub_self])
    simpa only [map_sub,eval_X,eval_C,sub_eq_zero] using hz
  have h0 : e (c 0) = u := he 0
  have h1 : e (c 1 + (m:ℂ)) = v := by
    rw [map_add,map_natCast]
    exact (congrArg (· + (m:L)) (he 1)).trans (sub_add_cancel _ _)
  have hx : p.1 j = c 1 + (m:ℂ) := point h1
  refine ⟨p,hp.1,?_,(lin_powers a _).symm.trans (point h0)⟩
  have h := norm_sub_le (c 1+(m:ℂ)) (c 1)
  have hl : (m:ℝ) ≤ ‖p.1 j‖ + ‖c 1‖ := by
    rw [hx]
    simpa only [add_sub_cancel_left,Complex.norm_natCast] using h
  have hu' := norm_le_pi_norm p.1 j
  linarith

/-- No open assumptions: the first ordinary-selector dependency of the
strict branch, exactly as declared in `Goals.lean`. -/
theorem initial_exists : InitialExists := by
  intro n V s _
  exact initial_of_unbounded_slices s (pencil_unbounded s)

end EAC.ResultI.StrictInitial
end
