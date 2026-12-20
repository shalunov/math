module

public import SKCloneOriginalWeightedCalendarSwap
public import SKCloneMarkedOscillatorSquare
import all SKR102ActualMarkedMidpointReflection

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal Classical
namespace SK
open Lean in
elab "r102PinnedPairedField " field:ident : term => do
  let source := Name.num (Name.str (Name.str .anonymous "_private")
    "SKR102ActualMarkedMidpointReflection") 0
  let id := Name.str (Name.str source "SK") field.getId.toString
  let _ ← Lean.getConstInfo id
  return Lean.mkConst id

set_option maxHeartbeats 800000

/-- Mixed first-half/reflected pin table is symmetric for the same
literal positive oscillator mark and the original Gibbs probability. -/
theorem r102_clone_actual_pure_oscillator_finite_symmetry {n : ℕ} {Γ β u w : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (hu : 0<u) (hw : 0<w) (g : Sample n)
    {S : Finset ℝ} (hs : ∀ t∈S,t∈Icc 0 (β/2)) (x y : HalfPins S n) :
    r102ReflectionMatrix S β (clonePanelMarked Γ β 0 (u • probeMark hb w) g) x y =
      r102ReflectionMatrix S β (clonePanelMarked Γ β 0 (u • probeMark hb w) g) y x := by
  by_cases hn : 0<n
  · let W := fun m (p : History n)=>Real.exp
      ((r102PinnedPairedField midpointAction) β u w m p)
    have tW (m : ℕ) : Tame (W m) :=
      ⟨((r102PinnedPairedField midpointAction_meas) (n:=n)
          hb hu hw m).exp,Real.exp ((n:ℝ)*(4*u)),fun p=>by
        change |Real.exp ((r102PinnedPairedField midpointAction)
          β u w m p)|≤_
        rw [abs_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
        exact (le_abs_self _).trans
          ((r102PinnedPairedField midpointAction_bound) hb hu hw m p)⟩
    have bW (m : ℕ) (p : History n) : |W m p|≤Real.exp ((n:ℝ)*(4*u)) := by
      change |Real.exp ((r102PinnedPairedField midpointAction)
        β u w m p)|≤_
      rw [abs_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
      exact (le_abs_self _).trans
        ((r102PinnedPairedField midpointAction_bound) hb hu hw m p)
    have lim : ∀ᵐ p ∂gibbsLoops (energy g) Γ β,
        Tendsto (fun m=>W m p) atTop (𝓝 (Real.exp (localMark β (u•probeMark hb w) p))) :=
      Eventually.of_forall fun p=>by
        rw [← r102_actual_positive_probe_action hb hu hw]
        exact Real.continuous_exp.continuousAt.tendsto.comp
          ((r102PinnedPairedField midpointAction_ae_limit) hn hb hu hw p)
    refine r102_original_marked_symmetry_of_weight_limits hg hb _ g W tW ?_ bW lim x y
    intro m
    let U := S∪r102HalfMidPins β m
    have hU : ∀ t∈U,t∈Icc 0 (β/2) := by
      intro t ht
      rcases Finset.mem_union.mp ht with h|h
      · exact hs _ h
      · exact r102_halfMidPins_in_half hb m _ h
    let f := (r102PinnedPairedField halfSelf) (n:=n) β u w m
    let G := (r102PinnedPairedField halfFeature) (n:=n) β u w m
    let A (v z : HalfPins U n) := Real.exp
      (f (fillTimes U v)+f (fillTimes U z)+∑ j : Fin n⊕Fin n,G j (fillTimes U v)*G j (fillTimes U z))
    refine ⟨U,Finset.subset_union_left,hU,A,?_,?_⟩
    · intro v z
      unfold A
      rw [add_comm (f (fillTimes U v)) (f (fillTimes U z))]
      exact congrArg (fun a=>Real.exp (f (fillTimes U z)+f (fillTimes U v)+a))
        (Finset.sum_congr rfl (fun _ _=>mul_comm _ _))
    · intro p
      have hF (l : ℝ→Cube n) :
          f (fillTimes U (fun t=>l t.val))=f l := by
        apply (r102PinnedPairedField halfSelf_dep)
        intro t ht
        have hTU : t∈U := Finset.mem_union_right _ ht
        simp only [fillTimes,dif_pos hTU]
      have hG (l : ℝ→Cube n) (j : Fin n⊕Fin n) :
          G j (fillTimes U (fun t=>l t.val))=G j l := by
        apply (r102PinnedPairedField halfFeature_dep)
        intro t ht
        have hTU : t∈U := Finset.mem_union_right _ ht
        simp only [fillTimes,dif_pos hTU]
      change Real.exp ((r102PinnedPairedField midpointAction)
        β u w m p)=A (forwardRead U p) (reflectRead U β p)
      rw [(r102PinnedPairedField midpointAction_finite_split) hb hu hw]
      let l : ℝ→Cube n := fun t=>spinPath p (β-t)
      change Real.exp (f (spinPath p)+f l+∑ j,G j (spinPath p)*G j l) =
        Real.exp (f (fillTimes U (fun t=>spinPath p t.val))+
          f (fillTimes U (fun t=>l t.val))+
          ∑ j,G j (fillTimes U (fun t=>spinPath p t.val))*G j (fillTimes U (fun t=>l t.val)))
      simp only [hF (spinPath p),hF l,hG (spinPath p),hG l]
  · have hz : n=0 := by omega
    subst n
    have ex : x=y := funext fun t=>funext fun i=>Fin.elim0 i
    rw [ex]

/-- Finite normalized same-original-disorder replica reflection for
one literal positive oscillator (a=0 and no artificial correction). -/
theorem r102_clone_actual_pure_oscillator_finite_reflection {Γ β u w : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (hu : 0<u) (hw : 0<w) :
    R102MarkedFiniteHalfReflection Γ β 0 (u • probeMark hb w) :=
  r102_clone_actual_pure_oscillator_replication_from_symmetry hg hb hu hw (fun _ g _ hs x y=>
    r102_clone_actual_pure_oscillator_finite_symmetry hg hb hu hw g hs x y)

end SK
#print axioms SK.r102_clone_actual_pure_oscillator_finite_symmetry
#print axioms SK.r102_clone_actual_pure_oscillator_finite_reflection
