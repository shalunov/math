module
public import Period10
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path
open Local
variable {n k m : ℕ} {V : Set (Point n)} {A : Rows k n}
  {S E : Set (Point k)} {f : (Coord k → ℂ) → ℂ} {R : Point k → Prop}
  {K : Type} [Field K] [Algebra ℂ K]
  {q : (Point k → ℂ) →ₐ[ℂ] K} {F : fiberRing q}
  {D : Display (q := q) F} {P : Pattern (ExpIndex k)}

def RowsAx : Prop := ∀ [Tame], ∀ a : ℝ, a ∈ Ioo (0:ℝ) 1 → AxAt a
def Charts (k m : ℕ) := ∀ p, 0 < p → p < k → Geo.UnitCharts k p (order p (heightExponent k (12*m)))
def ChartInput : Prop := ∀ k m, 2 ≤ k → 0 < m → Charts k m

theorem rows_of_ax (ax : DifferentialAx) : RowsAx := fun a _ => ax_specialize ax a

theorem exclude [Tame] (ax : RowsAx) (sg : PeriodSigns)
    (hc : ClosedG E) (he : ¬AtLeast E coords k)
    (hs : E ⊆ S) (hq : Generic S q) (hd : AddDim S 1) (hf : Free S) : ¬ WitnessArc D P E := by
  intro hw
  obtain ⟨a,⟨L⟩⟩ := lift_at hw
  exact L.impossible (ax a L.ha) hc he hs hq hd hf (period_rank sg L.ha L.alg L.an L.rm)

theorem quarter (ax : RowsAx) (sg : PeriodSigns) (hk : 2 ≤ k) (charts : Charts k m)
    (hc : ClosedG E) (he : ¬AtLeast E coords k)
    (hs : E ⊆ S) (hq : Generic S q) (hd : AddDim S 1) (hf : Free S)
    (hp : Prime F) (hz : fiberEval q F = 0) (hchar : noCharacter (q := q) F)
    (hm : 0 < m) (i : ExpIndex k) : quarterBound (q := q) E F i m := by
  by_contra h
  obtain ⟨D⟩ := display q F
  obtain ⟨P,_,hfew⟩ := only_periods hq hd hf hs hp hz hchar h D
  have ho := D.overflow hm hfew
  let w := heightExponent k (12*m)
  let _ : Tame := ⟨unary_of_one hk (w := w) (Geo.scale_charts (charts 1 (by omega) (by omega)))⟩
  exact exclude ax sg hc he hs hq hd hf (Geo.arc_of_charts hk (m := m) charts hc D P ho).2

theorem requested (ax : RowsAx) (sg : PeriodSigns) (charts : ChartInput)
    (hk : 2 ≤ k) (hv : Hyp S) (hf : Fold S) (hc : AddDim S 1)
    (hp : Principal S R f) : Served S R := by
  by_contra h
  apply with_generic hv.2.1
  intro K _ _ _ q hq
  obtain ⟨cl,drop⟩ := exceptional_drop hv.1 hf hq hp
  obtain ⟨F,hF,he⟩ := generic_equation hq hf hc
  obtain ⟨X,t,h₁,h₂,h₃,⟨M⟩⟩ := uniformize_of_plane plane_model (addValue q)
    (coordinates_generate q) (degree_one hq hc)
  obtain ⟨G,hG⟩ := failed_open hv hq hp h M hF he
  obtain ⟨i,_,m,hm,hno⟩ := hG.violates hv.1
  exact hno (quarter ax sg hk (charts k m hk hm) cl drop (fun _ h => h.1) hq hc hv.2.2.1 hF
    ((he F).mpr dvd_rfl) (avoid_character hv.1 hv.2.2.1 hq he) hm i)

theorem parent (ax : RowsAx) (sg : PeriodSigns) (charts : ChartInput) : ¬Geo.Parent9 := by
  rintro ⟨n,k,V,A,s,l,c,hc,_,hn,_⟩
  obtain ⟨hv,hf⟩ := tight_projection s.1 l.1.1
  obtain ⟨f,pr⟩ := principal (.parent s l c) hv
  exact hn (requested ax sg charts (parent_rank s l) hv hf hc pr)
end EAC.ResultI.Count.HP.Path
end
