module
public import StrictOriginalRootGeometry16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1700000
open Set Filter Topology Algebra MvPolynomial Metric Real Function MeromorphicOn MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread StrictCone StrictCone.Freeze15 EACJensen16.Raw16 EACJensen16.OldGrowth Divisor16 Phase15
variable {K:Type}[Field K][Algebra ℂ K]{n k m:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem full_physical_packing (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (A:Rows k n)(C:Rows m n)(f:LaurentOver (baseRing q (noneRows n)) k)(g:LaurentOver (baseRing q A) m):
    ∃ε:ℝ,0<ε ∧∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧∀ᶠu in 𝓝 v,∃ᶠs in 𝓝 u,∃O∈𝓝 (Freeze15.center s),IsOpen O ∧∃cap:ℕ,
    ∀(t:ℂ),t≠0→‖t‖≤1→∀(N:ℕ)(B:DifferentialLeaf (OldRing q A))(P:LaurentRing (Clock.T B.L) m)(S:Set PhysPlane),
      let F:=printedPlane w (noneRows n) A f t;let G:=printedPlane w A C g t
      let Z:=fun y:PhysPlane=>(residualPresentation A B P).atPoint C t (restored w t (pairVec y))
      ∀{l:ℕ}(x:Fin l→Vec 2),Injective x→
      (∀i,Fin.cons t (x i)∈O ∧(t,x i)∈U ∧0<fullMass F G (toPhys (x i)) ∧ AnalyticAt ℂ w.s (t,x i))→
      (∀i,∃(j:Fin 2)(T:ℝ),0<T ∧∃M:GraphDisc w A q t (x i) j T (fixedMark w A (rawSlow A f) t),∃r:ℝ,
        (N:ℤ)≤∑ᶠz,divisor (fun z=>(residualPresentation A B P).atPoint C t (restored w t (M.h z))) (closedBall 0 r) z ∧
        ∀z∈closedBall (0:ℂ) r,z∈ball (0:ℂ) (1/(16*T^3)) ∧ AnalyticAt ℂ w.s (t,M.h z) ∧dist (M.h z) (x i)≤ε*‖t‖^w.b ∧
          (t,M.h z)∈U ∧toPhys (M.h z)∈S)→
      (N:ℝ≥0∞)*(∑i,(fullMass F G (toPhys (x i)):ℝ≥0∞))≤(cap:ℝ≥0∞)*fullRegionMass F Z S:=by
  classical
  obtain ⟨ε,ep,U,un,op,ev⟩:=original_pitch_mass sf w base v vi A C f g
  refine ⟨ε,ep,U,un,op,?_⟩;apply ev.mono;intro v' vv;apply vv.mono;intro y hy
  obtain ⟨O,onb,oo,cap,charge⟩:=hy;refine ⟨O,onb,oo,cap,?_⟩
  intro t nt bt N B P S F G Z l x xi old targets
  choose j T tp M r mult data using targets
  let Q:=residualPresentation A B P
  let F₀:=fixedMark w A (rawSlow A f) t
  have re:F=F₀∘pairVec:=slow_plane_eq w A f t
  have clean(i):FullSmoothAt F G (toPhys (x i)):=(M i).full_source C g nt (tp i) (old i).2.2.2
  have test(i):= (M i).physical_counted_chart Q C nt (r:=r i) (pitch:=ε*‖t‖^w.b) (fun z hz=>
    let h:=data i z hz;⟨h.1,h.2.1,h.2.2.1⟩) (fun z hz=>mark_analytic w nt (data i z hz).2.1 _ _)
  have agree(i):Z∘(M i).plane=(fun z=>Q.atPoint C t (restored w t ((M i).h z))):=by
    funext z;change Q.atPoint C t (restored w t (pairVec (toPhys ((M i).h z))))=_;rw [of_toPhys]
  apply charge_to_full_total F Z (fun i=>(M i).plane) (fun i=>(M i).free) r N cap _ S (fun i=>by rw [agree i];exact mult i) (fun i=>(test i).1)
      (fun i p=>(t,pairVec p)∈U ∧dist (x i) (pairVec p)≤ε*‖t‖^w.b)
  · intro i z hz p
    obtain ⟨free,near,root,an,ta,ga,back⟩:=(test i).2 z hz
    have src:=data i z ((divisor (Z∘(M i).plane) _).supportWithinDomain hz)
    have eq:pairVec p=(M i).h z:=of_toPhys _
    refine ⟨free,src.2.2.2.2,⟨eq ▸ src.2.2.2.1,near⟩,?_,?_,ta,ga,?_⟩
    · rw [re];exact root
    · rw [re];exact an
    · rw [re];exact back
  · intro p ps a picked
    let I:=Finset.univ.filter fun i=>a i=true
    have hit(i:↥I):a i.val=true:=(Finset.mem_filter.mp i.property).2
    by_cases h:I.Nonempty
    · obtain ⟨i,ih⟩:=h
      have inU:=(picked i (hit ⟨i,ih⟩)).1
      have cap':=charge t nt bt (pairVec p) inU ↥I (fun i=>toPhys (x i.val)) (fun i j e=>Subtype.ext (xi (by simpa only [of_toPhys] using congrArg pairVec e)))
        (fun i=>by simpa only [of_toPhys] using (old i.val).1) (fun i=>by simpa only [of_toPhys] using (old i.val).2.1)
        (fun i=>by simpa only [of_toPhys] using (picked i.val (hit i)).2) (fun i=>⟨clean i.val⟩) (fun i=>(old i.val).2.2.1)
      rw [Finset.sum_coe_sort I (fun i=>fullMass F G (toPhys (x i)))] at cap'
      simpa only [I,Finset.sum_filter] using cap'
    · have empty:I=∅:=Finset.not_nonempty_iff_eq_empty.mp h
      rw [←Finset.sum_filter];change ∑i∈I,_≤_;rw [empty,Finset.sum_empty];exact Nat.zero_le _
end EAC.ResultI.Weighted15.Block16
end
