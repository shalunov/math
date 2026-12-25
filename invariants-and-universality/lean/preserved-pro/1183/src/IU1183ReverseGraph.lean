module
public import IU1183ControlledRim
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Reverse
universe u
set_option maxHeartbeats 1400000
variable {Y : Type u} [TopologicalSpace Y] {H : Type u} [NormedAddCommGroup H]

/-- Extend all three coordinates from the embedded copy. -/
theorem decode {I : Type u} (hx : MetricExtensor.{u} Y)
    {g : (ℓ²(I,ℝ) × Y) × ℓ²(I,ℝ) → ℓ²(I,ℝ)} (hg : IsClosedEmbedding g) :
    ∃ r : ℓ²(I,ℝ) → (ℓ²(I,ℝ) × Y) × ℓ²(I,ℝ), Continuous r ∧ LeftInverse r g := by
  obtain ⟨a,ca,ea⟩ := hilbert_extend hg (fun p => p.1.1) continuous_fst.fst
  obtain ⟨c,cc,ec⟩ := hilbert_extend hg Prod.snd continuous_snd
  let q (z : range g) := z.2.choose
  have he (z : range g) : g (q z) = z.val := z.2.choose_spec
  have hq : Continuous q := by
    rw [hg.isEmbedding.continuous_iff]
    exact continuous_subtype_val.congr fun z => (he z).symm
  obtain ⟨b,cb,eb⟩ := hx hg.isClosed_range (fun z => (q z).1.2) hq.fst.snd
  have e (p) : b (g p) = p.1.2 := by
    let z : range g := ⟨g p,mem_range_self p⟩
    exact (eb z).trans (congrArg (fun w => w.1.2) (hg.isEmbedding.injective (he z)))
  exact ⟨fun x => ((a x,b x),c x), (ca.prodMk cb).prodMk cc,
    fun p => Prod.ext (Prod.ext (ea p) (e p)) (ec p)⟩

/-- Write the full incoming datum into the last Hilbert coordinate. -/
def write (g : (H × Y) × H → H) (cg : Continuous g) :
    ((H × Y) × H × H) ≃ₜ ((H × Y) × H × H) where
  toFun p := (p.1,p.2.1,p.2.2 + g (p.1,p.2.1))
  invFun p := (p.1,p.2.1,p.2.2 - g (p.1,p.2.1))
  left_inv p := Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right _ _))
  right_inv p := Prod.ext rfl (Prod.ext rfl (sub_add_cancel _ _))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Move the first two coordinates while the stored code stays fixed. -/
theorem read (y₀ : Y) (pm : PairMotion Y) (b : H → Y) (cb : Continuous b)
    (T : (H × H) ≃ₜ (H × H)) (et : ∀ p, (T p).2 = p.2) :
    ∃ F : ((H × Y) × H × H) ≃ₜ ((H × Y) × H × H),
      (∀ x z h, F ((x,b z),h,z) = (((T (x,z)).1,y₀),h,z)) ∧
      ∀ p, (F p).1.1 = (T (p.1.1,p.2.2)).1 := by
  obtain ⟨_,M,_,cm,mi,me,_⟩ := pm univ (fun _ => univ_mem)
  let D := (H × Y) × H × H
  let f (t : (H × H) ≃ₜ (H × H)) (p : D) : D :=
    (((t (p.1.1,p.2.2)).1, M (b p.2.2) y₀ p.1.2),p.2)
  have cf (t) : Continuous (f t) := by
    refine Continuous.prodMk ?_ continuous_snd
    exact (t.continuous.comp (continuous_fst.fst.prodMk continuous_snd.snd)).fst.prodMk
      (cm.comp ((cb.comp continuous_snd.snd).prodMk
        (continuous_const.prodMk continuous_fst.snd)))
  have undo (t : (H × H) ≃ₜ (H × H)) (h : ∀ p, (t p).2 = p.2) :
      LeftInverse (f t.symm) (f t) := by
    intro p
    refine Prod.ext (Prod.ext ?_ (mi _ _ _)) rfl
    have ee : ((t (p.1.1,p.2.2)).1,p.2.2) = t (p.1.1,p.2.2) :=
      Prod.ext rfl (h (p.1.1,p.2.2)).symm
    change (t.symm ((t (p.1.1,p.2.2)).1,p.2.2)).1 = p.1.1
    rw [ee,t.symm_apply_apply]
  have ei (p) : (T.symm p).2 = p.2 := by
    simpa only [T.apply_symm_apply] using (et (T.symm p)).symm
  refine ⟨⟨⟨f T,f T.symm,undo T et,undo T.symm ei⟩,cf T,cf T.symm⟩,?_,fun _ => rfl⟩
  exact fun _ _ _ => Prod.ext (Prod.ext rfl (me _ _)) rfl

/-- Decode the input on the range of g, move both original coordinates,
then erase the stored input and place the translated pair at d. -/
theorem graph_move (g : (H × Y) × H → H) (cg : Continuous g)
    (y₀ : Y) (pm : PairMotion Y) (r : H → (H × Y) × H) (cr : Continuous r)
    (er : LeftInverse r g) (T : (H × H) ≃ₜ (H × H)) (et : ∀ p, (T p).2 = p.2)
    (move : ∀ z, T ((r z).1.1,z) = (g (r z),z))
    (R : Set (H × H)) (near : ∀ p, (p.1,(T p).1) ∈ R) (d : H × H) :
    ∃ F : ((H × Y) × H × H) ≃ₜ ((H × Y) × H × H),
      (∀ p : (H × Y) × H, F (p.1,p.2,0) = ((g p,y₀),d)) ∧
      ∀ p, (p.1.1,(F p).1.1) ∈ R := by
  obtain ⟨J,hJ,hp⟩ := read y₀ pm (fun z => (r z).1.2) cr.fst.snd T et
  let W := write g cg
  let B := Tube.translate (fun p : H × Y => d - ((r p.1).2,p.1))
    (continuous_const.sub ((cr.comp continuous_fst).snd.prodMk continuous_fst))
  refine ⟨(W.trans J).trans B,?_,?_⟩
  · intro p
    have hw : W (p.1,p.2,0) = (p.1,p.2,g p) :=
      Prod.ext rfl (Prod.ext rfl (zero_add _))
    have hj : J (p.1,p.2,g p) = ((g p,y₀),p.2,g p) := by
      have e := hJ p.1.1 (g p) p.2
      have m := move (g p)
      rw [er p] at m
      rw [er p,m] at e
      exact e
    change B (J (W (p.1,p.2,0))) = _
    rw [hw,hj]
    refine Prod.ext rfl ?_
    change (p.2,g p) + (d - ((r (g p)).2,g p)) = d
    rw [er p]
    exact add_sub_cancel _ _
  · intro p
    change (p.1.1,(J (W p)).1.1) ∈ R
    rw [hp]
    exact near (p.1.1,(W p).2.2)

#print axioms decode
#print axioms write
#print axioms read
#print axioms graph_move
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Reverse
end
