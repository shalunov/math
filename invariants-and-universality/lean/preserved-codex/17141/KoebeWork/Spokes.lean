import KoebeWork.Self
import KoebeWork.Ray

/-! Angular changes approaching a vertex along a spoke. -/
namespace PlanarHost.Regular
open Real SimpleGraph unitInterval Filter Topology
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} (J : Regular G)

def viewed (f : I → ℂ) (q : ℂ) := wind (fun u => f u - q)

theorem viewed_cont {f : I → ℂ} (hf : Continuous f) {q : ℂ} (hq : ∀ u, f u ≠ q) :
    ContinuousAt (viewed f) q := by
  let S := (Set.range f)ᶜ
  have hs : IsOpen S := (isCompact_range hf).isClosed.isOpen_compl
  have hm : q ∈ S := fun ⟨u,hu⟩ => hq u hu
  refine ContinuousOn.continuousAt (s := S) ?_ (hs.mem_nhds hm)
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_wind (f := fun q : S => fun u => f u - q.val)
    ((hf.comp continuous_snd).sub (continuous_subtype_val.comp continuous_fst))
    (fun p u => sub_ne_zero.mpr fun h => p.property ⟨u,h⟩)

def out (d e : G.Dart) :=
  viewed (fun u => J.γ e (tail J.ρ u)) (J.p e.fst) - jump (J.θ d) (J.θ e)

def B (d e : G.Dart) :=
  if d.fst = e.fst then J.out d e
  else if d.fst = e.snd then -J.out d e.symm
  else viewed (J.γ e) (J.p d.fst)

theorem noMeet (d e : G.Dart) (hne : d.edge ≠ e.edge)
    (t : I) (h₀ : t ≠ 0) (h₁ : t ≠ 1) (u : I) : J.γ e u ≠ J.γ d t :=
  fun h => (J.apart d e t u hne h.symm).elim h₀ h₁

private theorem out_cont (d e : G.Dart) (h : d.fst = e.fst) (hne : d.edge ≠ e.edge) :
    ContinuousAt (fun t => if t = 0 then J.out d e else viewed (J.γ e) (J.γ d t)) 0 := by
  let f (u : I) := J.γ e (tail J.ρ u)
  have hf : Continuous f := (J.cont e).comp (continuous_tail.comp
    (continuous_const.prodMk continuous_id))
  have hn (u : I) : f u ≠ J.γ d 0 := by
    rw [J.start,h,← J.start e]
    intro he
    have hz := J.simple e he
    have hp : 0 < (tail J.ρ u).val := by
      rw [tail_val]
      exact add_pos_of_pos_of_nonneg (coe_pos.mpr J.gt)
        (mul_nonneg (sub_nonneg.mpr (le_one _)) (nonneg _))
    exact (coe_pos.mp hp).ne' hz
  let g (t : I) := (1 - ((t.val / J.ρ.val : ℝ) : ℂ) * (J.vec d / J.vec e))
  have hg : Continuous g := by unfold g; fun_prop
  have hz : g 0 = 1 := by simp [g]
  have ha : ContinuousAt (fun t => (g t).arg) 0 :=
    (Complex.continuousAt_arg (x := g 0) (by rw [hz]; exact Complex.one_mem_slitPlane)).comp
      hg.continuousAt
  have hc : ContinuousAt (fun t => ((g t).arg - jump (J.θ d) (J.θ e)) +
      viewed f (J.γ d t)) 0 :=
    (ha.sub continuousAt_const).add ((viewed_cont hf hn).comp (J.cont d).continuousAt)
  refine hc.congr ?_
  filter_upwards [gt_mem_nhds J.gt] with t ht
  split
  next ht' =>
    subst t
    rw [hz,Complex.arg_one,J.start,h]
    unfold out
    dsimp only [f]
    ring
  next ht' =>
    have ht₁ : t ≠ 1 := (ht.trans (J.lt.trans_le (σ J.ρ).property.2)).ne
    have hde : d ≠ e := fun he => hne (he ▸ rfl)
    unfold viewed
    rw [wind_concat (f := fun u => J.γ e u - J.γ d t) ((J.cont e).sub continuous_const)
      (fun u => sub_ne_zero.mpr (J.noMeet d e hne t ht' ht₁ u)) J.ρ,
      J.spokeWind d e h hde t (pos_iff_ne_zero.mpr ht') ht.le]

private theorem start_cont (d e : G.Dart) (hne : d.edge ≠ e.edge) :
    ContinuousAt (fun t => if t = 0 then J.B d e else viewed (J.γ e) (J.γ d t)) 0 := by
  by_cases h : d.fst = e.fst
  · simpa only [B, ite_eq_left h] using J.out_cont d e h hne
  by_cases k : d.fst = e.snd
  · have hn : d.edge ≠ e.symm.edge := by
      rw [show e.symm.edge = e.edge from (G.dart_edge_eq_iff e.symm e).mpr (Or.inr rfl)]
      exact hne
    refine (J.out_cont d e.symm k hn).neg.congr ?_
    have ho : (0:I) < 1 := zero_lt_one
    filter_upwards [gt_mem_nhds ho] with t ht
    simp only [Pi.neg_apply]
    split
    next => rw [B,ite_eq_right h,ite_eq_left k]
    next ht' =>
      unfold viewed
      simp only [J.rev]
      rw [wind_reverse (f := fun u => J.γ e u - J.γ d t) ((J.cont e).sub continuous_const) (fun u =>
        sub_ne_zero.mpr (J.noMeet d e hne t ht' ht.ne u)),neg_neg]
  have hn (u : I) : J.γ e u ≠ J.γ d 0 := by
    rw [J.start]
    intro he
    rcases J.avoid e _ u he with rfl|rfl
    · rw [J.start] at he; exact h (J.inj he.symm)
    · rw [J.finish] at he; exact k (J.inj he.symm)
  refine ((viewed_cont (J.cont e) hn).comp (J.cont d).continuousAt).congr ?_
  filter_upwards with t
  simp only [Function.comp_apply]
  split
  next h0 => subst t; rw [J.start,B,ite_eq_right h,ite_eq_right k]
  next => rfl

private theorem otherChange (d e : G.Dart) (hn : d.edge ≠ e.edge) :
    ∃ C : I → ℝ, Continuous C ∧ C 0 = J.B d e ∧ C 1 = J.B d.symm e ∧
      ∀ t, t ≠ 0 → t ≠ 1 → (C t : Angle) = ((J.p e.snd - J.γ d t).arg : Angle)
        - (J.p e.fst - J.γ d t).arg := by
  let C (t : I) := if t = 0 then J.B d e else if t = 1 then J.B d.symm e
    else viewed (J.γ e) (J.γ d t)
  refine ⟨C, ?_, by simp [C], by simp [C], ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases h₀ : t = 0
    · subst t
      refine (J.start_cont d e hn).congr ?_
      filter_upwards [gt_mem_nhds (show (0:I) < 1 from zero_lt_one)] with s hs
      simp [C,hs.ne]
    by_cases h₁ : t = 1
    · subst t
      have hn' : d.symm.edge ≠ e.edge := by
        rw [show d.symm.edge = d.edge from (G.dart_edge_eq_iff d.symm d).mpr (Or.inr rfl)]
        exact hn
      have hc := J.start_cont d.symm e hn'
      rw [← symm_one] at hc
      refine (hc.comp (continuous_symm.continuousAt (x := 1))).congr ?_
      filter_upwards [lt_mem_nhds (show (0:I) < 1 from zero_lt_one)] with s hs
      simp [C,hs.ne',symm_eq_zero,J.rev]
    refine ((viewed_cont (J.cont e) (J.noMeet d e hn t h₀ h₁)).comp
      (J.cont d).continuousAt).congr ?_
    filter_upwards [lt_mem_nhds (pos_iff_ne_zero.mpr h₀),
      gt_mem_nhds (unitInterval.lt_one_iff_ne_one.mpr h₁)] with s hs hs'
    simp [C,hs.ne',hs'.ne]
  · intro t h₀ h₁
    unfold C
    rw [ite_eq_right h₀,ite_eq_right h₁,viewed,
      wind_coe (f := fun u => J.γ e u - J.γ d t) ((J.cont e).sub continuous_const)
        (fun u => sub_ne_zero.mpr (J.noMeet d e hn t h₀ h₁ u)),J.start,J.finish]


theorem edgeChange (d e : G.Dart) :
    ∃ C : I → ℝ, Continuous C ∧ C 0 = J.B d e ∧ C 1 = J.B d.symm e ∧
      ∃ k : Angle, ∀ t, t ≠ 0 → t ≠ 1 → (C t : Angle) =
        ((J.p e.snd - J.γ d t).arg : Angle) - (J.p e.fst - J.γ d t).arg + k := by
  by_cases he : e.edge = d.edge
  · obtain ⟨C,hC,h₀,h₁,hl⟩ := J.selfChange d
    have hf : J.B d d = C 0 := by simp [B,out,viewed,jump,h₀]
    have hg : J.B d.symm d = C 1 := by
      rw [B,ite_eq_right (show d.symm.fst ≠ d.fst from d.snd_ne_fst),ite_eq_left (show d.symm.fst = d.snd from rfl),h₁]
      simp [out,viewed,jump]
    rcases (G.dart_edge_eq_iff e d).mp he with rfl|rfl
    · exact ⟨C,hC,hf.symm,hg.symm,π,hl⟩
    · refine ⟨fun t => -C t,hC.neg,?_,?_, -(π : Angle),?_⟩
      · dsimp only
        rw [B,ite_eq_right (show d.fst ≠ d.symm.fst from d.fst_ne_snd),ite_eq_left (show d.fst = d.symm.snd from rfl),h₀]
        simp [out,viewed,jump]
      · dsimp only
        rw [h₁]
        simp [B,out,viewed,jump]
      · intro t ht hs
        rw [Angle.coe_neg,hl t ht hs]
        change -(_ + _) = ((J.p d.fst - J.γ d t).arg : Angle) -
          (J.p d.snd - J.γ d t).arg + _
        abel
  obtain ⟨C,hc,h₀,h₁,hl⟩ := J.otherChange d e (Ne.symm he)
  exact ⟨C,hc,h₀,h₁,0,fun t ht hs => by rw [hl t ht hs,add_zero]⟩

end
end PlanarHost.Regular
