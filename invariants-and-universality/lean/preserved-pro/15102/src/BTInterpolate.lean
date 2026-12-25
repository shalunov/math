import BTStageTest
import BHD

/-! On the spanning set the table specifies both coordinates. Outside
the locus of consistent data, a fixed basis still defines linear maps.
Each evaluation is measurable by finite linear combination. -/
namespace Blocks.Stage
open InvariantsUniversality.Deletion.SupportPacking
variable {k D : Type} [Field k] [AddCommGroup D] [Module k D]
    {m n : ℕ} {lie : Bool} {T : Set (Term k × Term k)}
    (F : Stage k m)

theorem basic_spans (he : Exact lie T n) (modl : Models lie T F.E.op) :
    Submodule.span k {z | ∃ x r w, F.basic (n := n) x r w = z} = ⊤ := by
  apply top_unique
  rw [← wordSet_span modl.1 (he.1 _ _ modl) F.gen]
  apply Submodule.span_mono
  rintro _ ⟨r,hr,v,rfl⟩
  let s : Fin (n+1) := ⟨r,Nat.lt_succ_of_le hr⟩
  refine ⟨padToWidth s (Prod.fst ∘ v),s,padToWidth s (Prod.snd ∘ v),?_⟩
  unfold basic
  simp only [padToWidth_liftSlot,Function.comp_apply,Prod.mk.eta]
  rfl

variable [MeasurableSpace D]
theorem interpolate (hadd : Measurable (fun z : D × D => z.1 + z.2))
    (hsmul : ∀ r : k, Measurable (fun z : D => r • z))
    (he : Exact lie T n) (modl : Models lie T F.E.op)
    {H : (Fin (n+1) → ℝ) → Sheet.Values n ℕ D} (hH : Measurable H)
    (pr : D × D → D) (mpr : Measurable pr) :
    ∃ f : (Fin m → ℝ) → F.E.V →ₗ[k] D, (∀ x, Measurable fun v => f v x) ∧
      ∀ v (u : F.E.V →ₗ[k] D),
        (∀ x r w, u (F.basic x r w) = pr (H (v ∘ x) r w)) → f v = u := by
  let Correct (v : Fin m → ℝ) (u : F.E.V →ₗ[k] D) :=
    ∀ x r w, u (F.basic x r w) = pr (H (v ∘ x) r w)
  have linear (z : F.E.V) : ∃ d : (Fin m → ℝ) → D, Measurable d ∧
      ∀ v u, Correct v u → d v = u z := by
    have hz : z ∈ Submodule.span k {z | ∃ x r w, F.basic (n := n) x r w = z} := by
      rw [F.basic_spans he modl]
      trivial
    refine Submodule.span_induction (p := fun z _ => ∃ d : (Fin m → ℝ) → D,
      Measurable d ∧ ∀ v u, Correct v u → d v = u z) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x,r,w,rfl⟩
      exact ⟨_,mpr.comp (eval_measurable hH x r w),fun v u hu => (hu x r w).symm⟩
    · exact ⟨fun _ => 0,measurable_const,fun _ u _ => (map_zero u).symm⟩
    · rintro x y _ _ ⟨a,ma,ha⟩ ⟨b,mb,hb⟩
      refine ⟨fun v => a v + b v,hadd.comp (ma.prodMk mb),fun v u hu => ?_⟩
      simp only [map_add,ha v u hu,hb v u hu]
    · rintro r x _ ⟨a,ma,ha⟩
      refine ⟨fun v => r • a v,(hsmul r).comp ma,fun v u hu => ?_⟩
      simp only [map_smul,ha v u hu]
  choose d md hd using linear
  let b := Module.Free.chooseBasis k F.E.V
  let f (v : Fin m → ℝ) : F.E.V →ₗ[k] D := b.constr k (fun i => d (b i) v)
  refine ⟨f,?_,?_⟩
  · intro x
    have hx : x ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; trivial
    refine Submodule.span_induction (p := fun z _ => Measurable fun v => f v z) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i,rfl⟩
      simp only [f,Module.Basis.constr_basis]
      exact md _
    · simp only [map_zero]
      exact measurable_const
    · intro y z _ _ hy hz
      simp only [map_add]
      exact hadd.comp (hy.prodMk hz)
    · intro r y _ hy
      simp only [map_smul]
      exact (hsmul r).comp hy
  · intro v u hu
    apply b.ext
    intro i
    rw [show f v (b i) = d (b i) v from b.constr_basis k _ _]
    exact hd _ _ _ hu

end Blocks.Stage
