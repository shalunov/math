module
public import WeightedIsolatedOrders16
public import WeightedSheetBank15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Function ENNReal
namespace EAC.ResultI.Weighted15
open Count.HP Count.HP.Local EACJensen16
variable {p n:ℕ}
theorem iso_card_bank {R:Space p→Space n→Prop}(fmt:codedFibres R):
    ∃B:ℕ,∀q,({z|isoF R q z}:Set (Space n)).encard≤B:=by
  obtain ⟨B,cap⟩:=point_count (iso_coded fmt)
  refine ⟨B,fun q=>?_⟩
  have h:=cap q (iso_discrete R q)
  have fi:=Local.Real14.Pfaff.finiteOfSize h
  rw [fi.encard_eq_coe_toFinset_card]
  exact_mod_cast h fi.toFinset (fun _ hx=>fi.mem_toFinset.mp hx)

variable {X:Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ:Measure X) [μ.IsAddHaarMeasure]
/-- Fixed-format area census over the whole countable atlas. Critical points
and positive-dimensional fibers can be present; only regular chart points
are ever counted. The constant precedes every continuous parameter and
depends on neither radius nor atlas cardinality. -/
theorem tame_atlas_area {R:Space p→Space n→Prop}(fmt:codedFibres R):
    ∃B:ℕ,∀{I:Type}[Countable I](Ω s:I→Set X)(χ:I→X→Space n)(φ:Space n→X)(u:X→Space p),
    (∀i,IsOpen (Ω i))→(∀i,MeasurableSet (s i))→(∀i,s i⊆Ω i)→
    (∀i,ContDiffOn ℝ 1 (φ∘χ i) (Ω i))→(∀i,InjOn (χ i) (s i))→
    Pairwise (Disjoint on (fun i=>χ i '' s i))→
    (∀i,∀z∈s i,(fderiv ℝ (φ∘χ i) z).det≠0→isoF R (u (φ (χ i z))) (χ i z))→
    ∀T:Set X,MeasurableSet T→(∀i,MapsTo (φ∘χ i) (s i) T)→
    (∑'i,∫⁻z in s i,ENNReal.ofReal |(fderiv ℝ (φ∘χ i) z).det| ∂μ)≤B*μ T:=by
  classical
  obtain ⟨B,cap⟩:=iso_card_bank fmt
  refine ⟨B,?_⟩
  intro I inst Ω s χ φ u os ms sub sm inj sep iso T mt hits
  let F:=fun i=>φ∘χ i
  let V:=fun i=>Ω i ∩ (fun z=>(fderiv ℝ (F i) z).det) ⁻¹' ({0}:Set ℝ)ᶜ
  have vo(i):IsOpen (V i):=(ContinuousLinearMap.continuous_det.comp_continuousOn
    ((sm i).continuousOn_fderiv_of_isOpen (os i) le_rfl)).isOpen_inter_preimage (os i) isClosed_singleton.isOpen_compl
  let t:=fun i=>s i∩V i
  have tm(i):MeasurableSet (t i):=(ms i).inter (vo i).measurableSet
  have same(i):(∫⁻z in s i,ENNReal.ofReal |(fderiv ℝ (F i) z).det| ∂μ)=∫⁻z in t i,ENNReal.ofReal |(fderiv ℝ (F i) z).det| ∂μ:=by
    have h:(∫⁻z in s i\V i,ENNReal.ofReal |(fderiv ℝ (F i) z).det| ∂μ)=0:=by
      calc _=∫⁻_ in s i\V i,(0:ℝ≥0∞) ∂μ:=by
             apply setLIntegral_congr_fun ((ms i).diff (vo i).measurableSet)
             intro z hz;have az:(fderiv ℝ (F i) z).det=0:=by by_contra ne;exact hz.2 ⟨sub i hz.1,ne⟩
             simp [az]
           _=0:=by simp
    have eq:=lintegral_inter_add_sdiff (μ:=μ) (fun z=>ENNReal.ofReal |(fderiv ℝ (F i) z).det|) (s i) (vo i).measurableSet
    simpa [h,t] using eq.symm
  choose part inc apart pmeas formula using fun i=>jacobian_target_sheets μ (F i) (Ω i) (t i) (os i) (tm i) (fun x hx=>sub i hx.1) (sm i)
  let S:Set (Space n):={x|isoF R (u (φ x)) x}
  let P:I×ℕ→Set (Space n):=fun a=>χ a.1 '' part a.1 a.2
  have ins(a:I×ℕ):P a⊆S:=by
    rintro _ ⟨z,h,rfl⟩;have good:=inc a.1 a.2 h;exact iso _ z good.1 good.2.2
  have small(i)(j):part i j⊆s i:=fun _ hz=>(inc i j hz).1
  have dis:Pairwise (Disjoint on P):=by
    rintro ⟨i,j⟩ ⟨i',j'⟩ neq
    by_cases h:i=i'
    · subst i';have ne:j≠j':=fun e=>neq (by rw [e])
      exact (apart i ne).image (inj i) (small i j) (small i j')
    · exact (sep h).mono (Set.image_mono (small i j)) (Set.image_mono (small i' j'))
  have image(a:I×ℕ):φ '' P a=F a.1 '' part a.1 a.2:=Set.image_image ..
  have bnd:=sheet_volume_bank μ φ S T P ins dis (fun a=>image a ▸ pmeas a.1 a.2)
    (fun a _ hz=>by obtain ⟨z,sz,rfl⟩:=hz;exact hits _ (small _ _ sz)) mt B
    (.of_forall (fun y=>le_trans (Set.encard_le_encard (show S∩φ ⁻¹' {y}⊆{z|isoF R (u y) z} from
      fun z h=> (show φ z=y from h.2) ▸ h.1)) (cap _)))
  change (∑'i,∫⁻z in s i,ENNReal.ofReal |(fderiv ℝ (F i) z).det| ∂μ)≤_
  simp_rw [same,formula]
  simpa only [image,ENNReal.tsum_prod'] using bnd
end EAC.ResultI.Weighted15
end

