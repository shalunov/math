module
public import StrictTropLog14

@[expose] public section
noncomputable section
open Set Cardinal Algebra MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {K : Type} [Field K] [IsAlgClosed K] [Algebra ℂ K]

theorem fixed_vec (d : ℕ) (D : Set ℂ) (hD : D.Countable) :
    ∃ c : Fin d → ℂ, ∀ a : Fin d → K, AlgebraicIndependent ℂ a →
      ∃ e : ℂ →+* K, (∀ d ∈ D, e d = algebraMap ℂ K d) ∧ ∀ i, e (c i) = a i := by
  classical
  let B := Subfield.closure D
  have hB : #B ≤ ℵ₀ := (Subfield.cardinalMk_closure_le_max D).trans
    (max_le (mk_le_aleph0_iff.mpr hD.to_subtype) le_rfl)
  have := Complex.ofReal_injective.uncountable
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis B ℂ
  have ht := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hT hB aleph0_lt_mk
  obtain ⟨b⟩ : Nonempty (T ≃ Fin d ⊕ T) := by
    rw [← Cardinal.eq, mk_sum, lift_id, lift_id, Cardinal.add_eq_right]
    · rw [← ht]; exact aleph0_lt_mk.le
    · rw [← ht]; exact mk_le_aleph0.trans aleph0_lt_mk.le
  let A := Algebra.adjoin B (range ((↑) : T → ℂ))
  let c := fun i : Fin d => algebraMap A ℂ (hT.1.aevalEquiv (X (b.symm (.inl i))))
  refine ⟨c,?_⟩
  intro a ha
  let L := Algebra.adjoin ℂ (range a)
  let r : Fin d → L := fun i => ⟨a i, Algebra.subset_adjoin (mem_range_self i)⟩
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


variable {W : Set (Point n)}
theorem signal_lattice (hc : ClosedG W) {q : (Point n → ℂ) →ₐ[ℂ] K}
    (hq : Generic W q) (i : Signals n) (ht : Transcendental ℂ (values q i)) :
    ∃ c : ℂ, ∀ m : ℕ, ∃ p ∈ W, signals p i = c + m := by
  classical
  obtain ⟨D,hD,record⟩ := record_equations hq signals
  obtain ⟨c,move⟩ := fixed_vec (K := K) 1 D hD
  refine ⟨c 0,?_⟩
  intro m
  have hm : IsAlgebraic ℂ (m : K) := by
    simpa only [map_natCast] using (isAlgebraic_algebraMap (A := K) (m:ℂ))
  have hu : Transcendental ℂ (values q i - (m:K)) := fun hh =>
    ht (by simpa only [sub_add_cancel] using hh.add hm)
  obtain ⟨e,hfix,he⟩ := move (fun _ => values q i - (m:K)) (algebraicIndependent_unique_type_iff.mpr hu)
  obtain ⟨p,hp⟩ := (specialized_irred hc (record e hfix)).1
  have he' : e (c 0 + m) = values q i := by
    rw [map_add,map_natCast, he]
    exact sub_add_cancel _ _
  have hz := hp.2 (MvPolynomial.X i - C (c 0+m)) (by simp only [map_sub,eval₂Hom_X',eval₂Hom_C,he',values,sub_self])
  exact ⟨p,hp.1,by simpa only [map_sub,eval_X,eval_C,sub_eq_zero] using hz⟩

/-- Positive-dimensional irreducible toric projection always has a nonzero
actual tropical weight (and this proof provides an escaping sequence). -/
theorem positive_tropical_weight (hc : ClosedG W) (hir : Irred W)
    (lo : AtLeast W Prod.snd 1) : ∃ w ∈ Trop W, w ≠ 0 := by
  classical
  apply with_generic hir
  intro L _ _ _ q hq
  obtain ⟨s,hs⟩ := lo
  let a : Fin 1 ↪ Coord n := ⟨Sum.inr ∘ s,Sum.inr_injective.comp s.injective⟩
  have dom : Dominant W (fun p j => coords p (a j)) := hs
  have hu := (algebraicIndependent_unique_type_iff.mp (ind_coords hq dom) :
    Transcendental ℂ (q fun p => p.2 (s (default : Fin 1))))
  let j := s (default : Fin 1)
  obtain ⟨c,hc'⟩ := signal_lattice hc hq (raw (.inr j)) hu
  apply nonzero_trop hc
  intro R
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp R + ‖c‖)
  obtain ⟨p,hp,he⟩ := hc' m
  change p.2 j = c + m at he
  have hnorm : (m:ℝ) ≤ ‖p.2 j‖ + ‖c‖ := by
    rw [he]; simpa only [add_sub_cancel_left,Complex.norm_natCast] using norm_sub_le (c+(m:ℂ)) c
  have hl : R < Real.log ‖p.2 j‖ := (Real.lt_log_iff_exp_lt (norm_pos_iff.mpr (hc.1 p hp j))).mpr (by linarith)
  have hh := norm_le_pi_norm (logvec p.2) j
  exact ⟨p,hp,hl.trans_le ((le_abs_self _).trans hh)⟩

/-- The top regular ray and pair of integral normals are not merely
conditionally available in dimension three: on the actual fibre some such
ray exists. Selection still has to ensure dominance on the additive cone. -/
theorem fiber_regular_direction {V W : Set (Point 3)} {R : Point 3 → Prop}
    (h : FiberModel V R W) : ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
      ∃ A : Rows 2 3, Indep A ∧ w ∈ RegularFlat W A ∧
        ∀ z, (∀ j, wt (A j) z = 0) ↔ ∃ t : ℝ, z = t • w := by
  obtain ⟨w,hw,hn⟩ := positive_tropical_weight h.closed h.irred h.codim.1
  exact ⟨w,hn,regular_curve_point h.closed h.codim.2 hw hn⟩

end EAC.ResultI.StrictCone
end
