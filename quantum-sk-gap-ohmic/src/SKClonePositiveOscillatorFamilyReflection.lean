module

public import SKClonePureOscillatorFullReflection
import all SKR102ActualMarkedMidpointReflection

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal Classical RealInnerProductSpace
namespace SK
set_option maxHeartbeats 1000000

/-- One literal finite family of positive oscillator marks.  The same
paired physical clock is used for the whole family; the proof does not
iterate single-mark reflection on a changed base measure. -/
theorem r102_clone_actual_oscillator_family_finite_cylinder {n : ℕ} {Γ β : ℝ}
    {J : Type} [Fintype J]
    (hg : 0≤Γ) (hb : 0<β) (u w : J→ℝ) (hu : ∀ j,0<u j) (hw : ∀ j,0<w j)
    (g : Sample n) {S : Finset ℝ} (hs : ∀ t∈S,t∈Icc 0 (β/2)) :
    let K := ∑ j,u j • probeMark hb (w j)
    (∀ x y,r102ReflectionMatrix S β (clonePanelMarked Γ β 0 K g) x y =
      r102ReflectionMatrix S β (clonePanelMarked Γ β 0 K g) y x) ∧
    (∀ F : HalfPins S n→ℝ,0≤∫ p,F (forwardRead S p)*F (reflectRead S β p) ∂
      clonePanelMarked Γ β 0 K g) := by
  intro K
  by_cases hn : 0<n
  · let ν := gibbsLoops (energy g) Γ β
    have hp : IsProbabilityMeasure ν := gibbs_probability (energy g) hg hb.le
    let L (m : ℕ) (p : History n) := ∑ j,(r102PinnedPairedField midpointAction) β (u j) (w j) m p
    let W (m : ℕ) (p : History n) := Real.exp (L m p)
    let C : ℝ := ∑ j,(n:ℝ)*(4*u j)
    have hL m (p : History n) : |L m p|≤C := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun j _=>(r102PinnedPairedField midpointAction_bound) hb (hu j) (hw j) m p))
    have tW (m : ℕ) : Tame (W m) := by
      have hM : Measurable (L m) := Finset.measurable_fun_sum _ (fun j _=>
        (r102PinnedPairedField midpointAction_meas) hb (hu j) (hw j) m)
      refine ⟨hM.exp,Real.exp C,?_⟩
      intro p
      change |Real.exp (L m p)|≤Real.exp C
      rw [abs_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
      exact (le_abs_self _).trans (hL m p)
    have bW (m : ℕ) (p : History n) : |W m p|≤Real.exp C := by
      change |Real.exp (L m p)|≤Real.exp C
      rw [abs_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
      exact (le_abs_self _).trans (hL m p)
    have lim : ∀ᵐ p ∂ν,Tendsto (fun m=>W m p) atTop (𝓝 (Real.exp (localMark β K p))) := by
      filter_upwards with p
      have e (j : J) : Tendsto (fun m=>(r102PinnedPairedField midpointAction) β (u j) (w j) m p)
          atTop (𝓝 (localMark β (u j • probeMark hb (w j)) p)) := by
        rw [← r102_actual_positive_probe_action hb (hu j) (hw j)]
        exact (r102PinnedPairedField midpointAction_ae_limit) hn hb (hu j) (hw j) p
      have EL : ∑ j,localMark β (u j • probeMark hb (w j)) p=localMark β K p := by
        simp only [localMark,K,sum_inner,Finset.mul_sum]
      have LL : Tendsto (fun m=>L m p) atTop (𝓝 (localMark β K p)) := by
        rw [← EL]
        exact tendsto_finsetSum _ (fun j _=>e j)
      exact Real.continuous_exp.continuousAt.tendsto.comp LL
    let T (m : ℕ) := S∪r102HalfMidPins β m
    have hT (m : ℕ) : ∀ t∈T m,t∈Icc 0 (β/2) := by
      intro t ht
      rcases Finset.mem_union.mp ht with p|p
      · exact hs _ p
      · exact r102_halfMidPins_in_half hb m _ p
    let f (m : ℕ) (s : ℝ→Cube n) :=
      ∑ j,(r102PinnedPairedField halfSelf) β (u j) (w j) m s
    let G (m : ℕ) (k : J×(Fin n⊕Fin n)) :=
      (r102PinnedPairedField halfFeature) β (u k.1) (w k.1) m k.2
    have fdep (m : ℕ) : DependsAt (T m) (f m) := by
      intro x y eq
      apply Finset.sum_congr rfl
      intro j _
      exact (r102PinnedPairedField halfSelf_dep) _ _ _ _ _ _
        (fun t ht=>eq t (Finset.mem_union_right _ ht))
    have Gdep (m : ℕ) (k : J×(Fin n⊕Fin n)) : DependsAt (T m) (G m k) := by
      intro x y eq
      exact (r102PinnedPairedField halfFeature_dep) _ _ _ _ _ _ _
        (fun t ht=>eq t (Finset.mem_union_right _ ht))
    have splitA (m : ℕ) (p : History n) : L m p =
        f m (spinPath p)+f m (fun t=>spinPath p (β-t))+
          ∑ k,reflectedPair β (G m k) p := by
      unfold L f
      simp_rw [(r102PinnedPairedField midpointAction_finite_split) hb (hu _) (hw _)]
      rw [Fintype.sum_prod_type,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    have markedMatrix : ∀ x y,r102ReflectionMatrix S β (clonePanelMarked Γ β 0 K g) x y =
      r102ReflectionMatrix S β (clonePanelMarked Γ β 0 K g) y x := by
      apply r102_original_marked_symmetry_of_weight_limits hg hb K g W tW _ bW lim
      intro m
      let A (v z : HalfPins (T m) n) := Real.exp
        (f m (fillTimes (T m) v)+f m (fillTimes (T m) z)+
          ∑ k,G m k (fillTimes (T m) v)*G m k (fillTimes (T m) z))
      refine ⟨T m,Finset.subset_union_left,hT m,A,?_,?_⟩
      · intro v z
        unfold A
        rw [add_comm (f m (fillTimes (T m) v)) (f m (fillTimes (T m) z))]
        exact congrArg (fun a=>Real.exp (f m (fillTimes (T m) z)+f m (fillTimes (T m) v)+a))
          (Finset.sum_congr rfl (fun _ _=>mul_comm _ _))
      · intro p
        have hfill (l : ℝ→Cube n) : ∀ t∈T m,fillTimes (T m) (fun z=>l z.val) t=l t := by
          intro t ht
          simp only [fillTimes,dif_pos ht]
        have hF (l : ℝ→Cube n) : f m (fillTimes (T m) (fun t=>l t.val))=f m l :=
          fdep m _ _ (hfill l)
        have hG (l : ℝ→Cube n) (k : J×(Fin n⊕Fin n)) :
            G m k (fillTimes (T m) (fun t=>l t.val))=G m k l :=
          Gdep m k _ _ (hfill l)
        change Real.exp (L m p)=A (forwardRead (T m) p) (reflectRead (T m) β p)
        rw [splitA]
        let l : ℝ→Cube n := fun t=>spinPath p (β-t)
        change Real.exp (f m (spinPath p)+f m l+∑ k,G m k (spinPath p)*G m k l) =
          Real.exp (f m (fillTimes (T m) (fun t=>spinPath p t.val))+
            f m (fillTimes (T m) (fun t=>l t.val))+
            ∑ j,G m j (fillTimes (T m) (fun t=>spinPath p t.val))*G m j (fillTimes (T m) (fun t=>l t.val)))
        simp only [hF (spinPath p),hF l,hG (spinPath p),hG l]
    refine ⟨markedMatrix,?_⟩
    intro F
    let F' (s : ℝ→Cube n) := F (fun t=>s t.val)
    have hF : DependsAt S F' := by
      intro x y hx
      exact congrArg F (funext fun t=>hx t.val t.property)
    have sqW (m : ℕ) : CylinderHalfPositive β ν S (W m) := by
      intro test hTest
      have hQ : DependsAt (T m) (fun x=>Real.exp (f m x)*test x) := fun x y e=>by
        change Real.exp (f m x)*test x=Real.exp (f m y)*test y
        rw [fdep m _ _ e,hTest x y (fun t ht=>e t (Finset.mem_union_left _ ht))]
      have hcross := (r102_half_positive_finite_rank (tame_const (1:ℝ))
        (r102_original_base_half_positive hg hb g (hT m)) Finset.univ (G m) (Gdep m)).2 _ hQ
      refine hcross.trans_eq ?_
      apply integral_congr_ae
      exact Eventually.of_forall (fun p=>by
        change (1*Real.exp (∑ k,reflectedPair β (G m k) p))*
          reflectedPair β (fun x=>Real.exp (f m x)*test x) p = W m p*reflectedPair β test p
        rw [one_mul,show W m p=Real.exp (L m p) from rfl,splitA]
        simp only [reflectedPair,Real.exp_add]
        ring)
    rw [r102_clone_marked_zero_correction_eq]
    exact r102_original_marked_reflection_of_calendar_limit hg hb K g hF W tW sqW bW lim
  · have hz : n=0 := by omega
    subst n
    constructor
    · intro x y
      have ex : x=y := funext fun t=>funext fun i=>Fin.elim0 i
      rw [ex]
    · intro F
      apply integral_nonneg
      intro p
      change 0≤F (forwardRead S p)*F (reflectRead S β p)
      have e : forwardRead S p=reflectRead S β p := by
        funext t i
        exact Fin.elim0 i
      rw [← e]
      exact mul_self_nonneg _

/-- Finite many physical positive oscillators, the exact summed
mark at a=0, arbitrary joined physical finite replica cylinders. -/
theorem r102_clone_actual_oscillator_family_finite_reflection {Γ β : ℝ}
    {J : Type} [Fintype J] (hg : 0≤Γ) (hb : 0<β)
    (u w : J→ℝ) (hu : ∀ j,0<u j) (hw : ∀ j,0<w j) :
    R102MarkedFiniteHalfReflection Γ β 0 (∑ j,u j • probeMark hb (w j)) := by
  refine r102_marked_finite_from_single_copy hg hb ?_ ?_
  · intro n g S hs
    exact (r102_clone_actual_oscillator_family_finite_cylinder hg hb u w hu hw g hs).1
  · intro n g S hs
    exact (r102_clone_actual_oscillator_family_finite_cylinder hg hb u w hu hw g hs).2

end SK
#print axioms SK.r102_clone_actual_oscillator_family_finite_cylinder
#print axioms SK.r102_clone_actual_oscillator_family_finite_reflection
