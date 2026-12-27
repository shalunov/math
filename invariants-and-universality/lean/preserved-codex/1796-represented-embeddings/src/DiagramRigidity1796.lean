import RationalCodes1796

/-! Different dense realizations of one generic diagram have the same
rational relations, including the equivalence on duplicate labels. -/
noncomputable section
namespace IU1796.Diagram
open Cardinal Filter Topology EastonBV IU1631 IU1794 IU1794.Extension UniformSpace
universe u v w
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
  {M : Hull.{u}} {G : Generic M B} {D : Type v} {E : Type w}
  [NormedAddCommGroup D] [NormedSpace ℚ D] [NormedAddCommGroup E] [NormedSpace ℚ E]
  {P : IU1796.Presentation G (Color κ) D} {Q : IU1796.Presentation G (Color κ) E}
  {F : Subfield ℝ} {h : ℵ₀ ≤ κ}

theorem rigid {x y : Name B} (e : Same G x y) (a : Describes h x P) (b : Describes h y Q) :
    ∃ f : D →ₗᵢ[ℚ] E, ∀ i, f (P.d i) = Q.d i := by
  have move (z : Name B) : In G z x ↔ In G z y :=
    ⟨fun t => t.move (reflexive _ _) e,fun t => t.move (reflexive _ _) e.symm⟩
  have add (i j) : P.plus i j = Q.plus i j :=
    (a.1 i j _).mp ((move _).mpr ((b.1 i j _).mpr rfl))
  have smul (q i) : P.scale q i = Q.scale q i :=
    (a.2.1 q i _).mp ((move _).mpr ((b.2.1 q i _).mpr rfl))
  have length (i) : ‖P.d i‖ = ‖Q.d i‖ := eq_of_forall_rat_lt_iff_lt fun r =>
    (a.2.2 i r).symm.trans ((move _).trans (b.2.2 i r))
  have compat (i j) (s : P.d i = P.d j) : Q.d i = Q.d j := by
    have z := length (P.plus i (P.scale (-1) j))
    rw [P.add_eq,P.smul_eq,neg_one_smul,s,add_neg_cancel,norm_zero,
      add,smul,Q.add_eq,Q.smul_eq,neg_one_smul,← sub_eq_add_neg] at z
    exact sub_eq_zero.mp (norm_eq_zero.mp z.symm)
  choose pick hp using P.onto
  let f (x : D) := Q.d (pick x)
  have lab (i) : f (P.d i) = Q.d i := compat _ _ (hp _)
  refine ⟨{ toFun := f
            map_add' := ?_
            map_smul' := ?_
            norm_map' := ?_ },lab⟩
  · intro d d'
    obtain ⟨i,rfl⟩ := P.onto d
    obtain ⟨j,rfl⟩ := P.onto d'
    rw [← P.add_eq,lab,lab,lab,add,Q.add_eq]
  · intro q d
    obtain ⟨i,rfl⟩ := P.onto d
    rw [← P.smul_eq,lab,lab,smul,Q.smul_eq]
    rfl
  · intro d
    obtain ⟨i,rfl⟩ := P.onto d
    exact (congrArg norm (lab i)).trans (length i).symm

attribute [local instance] realSpace restricted codedSpace

variable {S : Submodule F (Completion D)} {T : Submodule F (Completion E)}

theorem transport (f : D →ₗᵢ[ℚ] E) (hf : ∀ i, f (P.d i) = Q.d i)
    (s : Completes P S) (t : Completes Q T) :
    ∃ g : S →ₗᵢ[F] T, ∀ x : S, (g x).val = f.completion x.val := by
  have incl (x : S) : f.completion x.val ∈ T := by
    obtain ⟨a,ha,lim⟩ := (s.1 _).mp x.property
    refine (t.1 _).mpr ⟨a,ha,?_⟩
    have z := (f.completion.continuous.tendsto _).comp lim
    simpa only [Function.comp_def,IU1796.Presentation.atLabel,
      LinearIsometry.completion_apply_coe,hf] using z
  refine ⟨{ toFun := fun x => ⟨_,incl x⟩
            map_add' := fun x y => Subtype.ext (map_add f.completion x.val y.val)
            map_smul' := fun r x => Subtype.ext (map_real_smul f.completion
              f.completion.continuous r.val x.val)
            norm_map' := fun x => f.completion.norm_map x.val },fun x => rfl⟩

def SharedStream (P : IU1796.Presentation G (Color κ) D)
    (Q : IU1796.Presentation G (Color κ) E) (x : Completion D) (y : Completion E) : Prop :=
  ∃ a, NamedStream G a ∧ Tendsto (P.atLabel ∘ a) atTop (𝓝 x) ∧ Tendsto (Q.atLabel ∘ a) atTop (𝓝 y)

theorem unique_space {z z' : Name B} (eq : Same G z z') (a : Describes h z P)
    (b : Describes h z' Q) (s : Completes P S) (t : Completes Q T) :
    ∃ e : S ≃ₗᵢ[F] T, ∀ x y, e x = y ↔ SharedStream P Q x.val y.val := by
  obtain ⟨f,hf⟩ := rigid eq a b
  obtain ⟨g,hg⟩ := transport f hf s t
  have read (x : S) (y : T) (r : ℕ → Trace M (Color κ))
      (p : Tendsto (P.atLabel ∘ r) atTop (𝓝 x.val))
      (q : Tendsto (Q.atLabel ∘ r) atTop (𝓝 y.val)) : g x = y := by
    apply Subtype.ext
    rw [hg]
    apply tendsto_nhds_unique _ q
    simpa only [Function.comp_def,IU1796.Presentation.atLabel,
      LinearIsometry.completion_apply_coe,hf] using (f.completion.continuous.tendsto _).comp p
  have onto (y : T) : ∃ x, g x = y := by
    obtain ⟨r,hr,q⟩ := (t.1 _).mp y.property
    obtain ⟨u,hu⟩ := rigid eq.symm b a
    have p : Tendsto (P.atLabel ∘ r) atTop (𝓝 (u.completion y.val)) := by
      simpa only [Function.comp_def,IU1796.Presentation.atLabel,
        LinearIsometry.completion_apply_coe,hu] using (u.completion.continuous.tendsto _).comp q
    exact ⟨⟨_,(s.1 _).mpr ⟨r,hr,p⟩⟩,read _ _ r p q⟩
  refine ⟨LinearIsometryEquiv.ofSurjective g onto,fun x y => ?_⟩
  change g x = y ↔ _
  constructor
  · rintro rfl
    obtain ⟨r,hr,p⟩ := (s.1 _).mp x.property
    refine ⟨r,hr,p,?_⟩
    rw [hg]
    simpa only [Function.comp_def,IU1796.Presentation.atLabel,
      LinearIsometry.completion_apply_coe,hf] using (f.completion.continuous.tendsto _).comp p
  · rintro ⟨r,_,p,q⟩
    exact read x y r p q

end IU1796.Diagram
