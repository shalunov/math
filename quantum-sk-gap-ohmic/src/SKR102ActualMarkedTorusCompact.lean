module

public import SKR102ActualMarkedAnnealedCompact
public import SKR102OriginalMarkedStationarityJoin

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory AddCircle
open scoped Topology RealInnerProductSpace
namespace SK

def r102ClosedPairMap (p : R102ClosedPair) : R102UnitCircle×R102UnitCircle :=
  ((p.1.val:R102UnitCircle),(p.2.val:R102UnitCircle))

def r102ClosedZero : R102ClosedUnit := ⟨0,by constructor <;> norm_num⟩
def r102ClosedOne : R102ClosedUnit := ⟨1,by constructor <;> norm_num⟩

private def r102ClosedEndpointPos (x : R102ClosedUnit) : R102ClosedUnit :=
  if x=r102ClosedZero then r102ClosedOne else x

private theorem r102_closed_endpoint_pos_mem (x : R102ClosedUnit) :
    (r102ClosedEndpointPos x).val∈Ioc (0:ℝ) 1 := by
  by_cases h : x=r102ClosedZero
  · simp [r102ClosedEndpointPos,h,r102ClosedOne]
  · have hw : x.val≠0 := fun e=>h (Subtype.ext e)
    simpa [r102ClosedEndpointPos,h] using (show x.val∈Ioc (0:ℝ) 1 from
      ⟨lt_of_le_of_ne x.property.1 (Ne.symm hw),x.property.2⟩)

private theorem r102_closed_endpoint_circle (x : R102ClosedUnit) :
    ((r102ClosedEndpointPos x).val:R102UnitCircle)=(x.val:R102UnitCircle) := by
  by_cases h : x=r102ClosedZero
  · subst x
    simp [r102ClosedEndpointPos,r102ClosedOne,r102ClosedZero,AddCircle.coe_period]
  · simp [r102ClosedEndpointPos,h]

/-- Matching actual zero/one endpoints suffice for the ordinary
quotient topology on the two-clock torus. No diagonal-stationarity
claim is made by this gluing step. -/
theorem r102_closed_pair_factor_through_torus (F : C(R102ClosedPair,ℝ))
    (hL : ∀ t : R102ClosedUnit,F (r102ClosedZero,t)=F (r102ClosedOne,t))
    (hR : ∀ s : R102ClosedUnit,F (s,r102ClosedZero)=F (s,r102ClosedOne)) :
    ∃ H : C(R102UnitCircle×R102UnitCircle,ℝ),∀ p : R102ClosedPair,H (r102ClosedPairMap p)=F p := by
  let _ : CompactSpace R102ClosedUnit := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc (x y : R102ClosedUnit) (h : (x.val:R102UnitCircle)=(y.val:R102UnitCircle)) :
      r102ClosedEndpointPos x=r102ClosedEndpointPos y := by
    apply Subtype.ext
    have hx := r102_closed_endpoint_pos_mem x
    have hy := r102_closed_endpoint_pos_mem y
    rw [← show (0:ℝ)+1=1 by norm_num] at hx hy
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p:=(1:ℝ)) (a:=0) hx hy).mp
      ((r102_closed_endpoint_circle x).trans (h.trans (r102_closed_endpoint_circle y).symm))
  have fiber (p q : R102ClosedPair) (h : r102ClosedPairMap p=r102ClosedPairMap q) : F p=F q := by
    have h1 : r102ClosedEndpointPos p.1=r102ClosedEndpointPos q.1 := hc _ _ (congrArg Prod.fst h)
    have h2 : r102ClosedEndpointPos p.2=r102ClosedEndpointPos q.2 := hc _ _ (congrArg Prod.snd h)
    have ep (p : R102ClosedPair) : F p=F (r102ClosedEndpointPos p.1,r102ClosedEndpointPos p.2) := by
      rcases p with ⟨s,t⟩
      have e1 : F (s,t)=F (r102ClosedEndpointPos s,t) := by
        by_cases hs : s=r102ClosedZero
        · rw [r102ClosedEndpointPos,if_pos hs,hs,hL]
        · rw [r102ClosedEndpointPos,if_neg hs]
      have e2 : F (r102ClosedEndpointPos s,t)=F (r102ClosedEndpointPos s,r102ClosedEndpointPos t) := by
        by_cases ht : t=r102ClosedZero
        · have hz : r102ClosedEndpointPos t=r102ClosedOne := if_pos ht
          rw [hz,ht,hR]
        · have hz : r102ClosedEndpointPos t=t := if_neg ht
          rw [hz]
      exact e1.trans e2
    exact (ep p).trans ((congrArg F (Prod.ext h1 h2)).trans (ep q).symm)
  have hs : Function.Surjective r102ClosedPairMap := by
    rintro ⟨s,t⟩
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective s
    obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective t
    refine ⟨(⟨Int.fract x,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,
      ⟨Int.fract y,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩),?_⟩
    exact Prod.ext ((AddCircle.coe_fract x).trans hx) ((AddCircle.coe_fract y).trans hy)
  have hcont : Continuous r102ClosedPairMap :=
    (((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val).comp continuous_fst).prodMk
      (((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val).comp continuous_snd)
  let J := fun z=>F (hs z).choose
  have ju (p : R102ClosedPair) : J (r102ClosedPairMap p)=F p :=
    fiber _ _ (hs (r102ClosedPairMap p)).choose_spec
  have jc : Continuous J := (IsQuotientMap.of_surjective_continuous hs hcont).continuous_iff.mpr (by
    rw [show J ∘ r102ClosedPairMap=F from funext ju]
    exact F.continuous)
  exact ⟨⟨J,jc⟩,ju⟩

private theorem r102_annealed_pair_symm {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (a : ℝ) (X : Kern) (n : ℕ) (s t : ℝ) :
    r102OriginalAnnealedPair hg hb a X n (s,t)=r102OriginalAnnealedPair hg hb a X n (t,s) :=
  integral_congr_ae (ae_of_all _ (fun p=>original_overlap_comm (spinPath p (β*s)) (spinPath p (β*t))))

private theorem r102_annealed_pair_left_seam {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (a : ℝ) (X : Kern) (n : ℕ) (t : ℝ) :
    r102OriginalAnnealedPair hg hb a X n (0,t)=r102OriginalAnnealedPair hg hb a X n (1,t) := by
  rw [r102_original_annealed_pair_disintegration,r102_original_annealed_pair_disintegration]
  apply integral_congr_ae
  refine ae_of_all _ fun g=>integral_congr_ae ?_
  filter_upwards [r102_original_marked_exact_seam hg hb X g] with p hp
  change overlap (spinPath p (β*0)) (spinPath p (β*t))=
    overlap (spinPath p (β*1)) (spinPath p (β*t))
  rw [mul_zero,mul_one,hp]

/-- Exact selected marked/corrected phase limits are continuous and
symmetric on the closed circle, including the true periodic seam.
The limit is still separate from any analytic stationarity step. -/
theorem r102_original_annealed_torus_compact {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (a : ℝ) (X : Kern) :
    ∃ φ : ℕ→ℕ,Tendsto φ atTop atTop ∧ ∃ H : C(R102UnitCircle×R102UnitCircle,ℝ),
      (∀ s t,H (s,t)=H (t,s)) ∧
      TendstoUniformly
        (fun k v=>r102OriginalAnnealedPair hg hb a X (φ k) (r102ClosedPairLinear v))
          (fun v=>H (r102ClosedPairMap v)) atTop := by
  obtain ⟨φ,hφ,F,hF⟩ := r102_original_annealed_square_compact hg hb a X
  have fr (s t : R102ClosedUnit) : F (s,t)=F (t,s) := by
    apply tendsto_nhds_unique (hF.tendsto_at (s,t))
    refine (hF.tendsto_at (t,s)).congr fun k=>?_
    exact r102_annealed_pair_symm hg hb a X (φ k) t.val s.val
  have hl (t : R102ClosedUnit) : F (r102ClosedZero,t)=F (r102ClosedOne,t) := by
    apply tendsto_nhds_unique (hF.tendsto_at (r102ClosedZero,t))
    refine (hF.tendsto_at (r102ClosedOne,t)).congr fun k=>?_
    exact (r102_annealed_pair_left_seam hg hb a X (φ k) t.val).symm
  have hr (s : R102ClosedUnit) : F (s,r102ClosedZero)=F (s,r102ClosedOne) :=
    (fr _ _).trans ((hl s).trans (fr _ _))
  obtain ⟨H,hH⟩ := r102_closed_pair_factor_through_torus F hl hr
  refine ⟨φ,hφ,H,?_,?_⟩
  · intro s t
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective s
    obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective t
    let p : R102ClosedUnit := ⟨Int.fract x,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
    let q : R102ClosedUnit := ⟨Int.fract y,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
    have pe : (p.val:R102UnitCircle)=s := (AddCircle.coe_fract x).trans hx
    have qe : (q.val:R102UnitCircle)=t := (AddCircle.coe_fract y).trans hy
    have ph := hH (p,q)
    change H ((p.val:R102UnitCircle),(q.val:R102UnitCircle))=F (p,q) at ph
    rw [pe,qe] at ph
    have qh := hH (q,p)
    change H ((q.val:R102UnitCircle),(p.val:R102UnitCircle))=F (q,p) at qh
    rw [pe,qe] at qh
    exact ph.trans ((fr p q).trans qh.symm)
  · rwa [show (fun v=>H (r102ClosedPairMap v))=F from funext hH]

#print axioms SK.r102_closed_pair_factor_through_torus
#print axioms SK.r102_original_annealed_torus_compact
end SK

