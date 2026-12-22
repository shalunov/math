module
public import OrdinaryPositiveFrame16
public import OrdinaryNewtonMarked16
public import WeightedPrescribedDegree15
public import StrictIntrinsicTorus16
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Ordinary16
open Normal14 Toric16 Toric16.General16
variable {n d k:ℕ} {W:Set (Point n)}
def chart0 (W:Set (Point n)):=chartVar W (fun _=>false)
theorem include_chart0 {p:Point n} (pW:p∈W):p.2∈chart0 W:=by
  apply to_hull
  exact ⟨p.2,⟨p,pW,rfl⟩,funext fun i=>by simp [Toric16.flip]⟩
theorem chart0_trace (m:Model W d) {x:Vec n} (xt:Torus x):x∈chart0 W↔x∈Prod.snd '' W:=by
  rw [chart0,actual_trace_gen m _ xt]
  change x∈Toric16.flip _ '' (Prod.snd '' W) ↔ _
  have e:Toric16.flip (fun _:Fin n=>false)=id:=by funext v i; simp [Toric16.flip]
  rw [e,Set.image_id]
def plain (B:Rows k n) (i:Fin k):BP n:=∏j,(X j)^((B i j).toNat)
theorem eval_plain (B:Rows k n) (pos:∀i j,0<B i j) (y:Vec n) (i):
    eval y (plain B i)=monMap B y i:=by
  simp only [plain,map_prod,map_pow,eval_X,monMap,chi]
  apply Finset.prod_congr rfl;intro j _
  rw [←zpow_natCast,Int.toNat_of_nonneg (pos i j).le]
theorem tor_of_plain {B:Rows k n} (pos:∀i j,0<B i j) (i:Fin k) (y:Vec n) (live:monMap B y i≠0):Torus y:=by
  intro j zero
  apply live;apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [zero];exact zero_zpow _ (pos i j).ne'

/-- An actual full-degree algebraic root presentation of a toric variety,
with finite proper logarithmic control on every fibre, in one
strictly-positive character frame. -/
theorem true_root_chart {W:Set (Point (d+2))} (m:Model W d):
    ∃B:Rows d (d+2),(∀i j,0<B i j) ∧ Dominant W (fun p=>monMap B p.2) ∧
    Nonempty (Weighted15.RootChart (chart0 W) (plain B)) ∧
    ∃C:ℝ,0<C ∧ ∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖):=by
  obtain ⟨B,pos,dom,C,cp,proper,_⟩:=positive_dominant_frame m.closed m.irred m.codim.1 m.codim.2
  refine ⟨B,pos,dom,Weighted15.prescribed_root_chart _ (chart_prime_gen m _) (fun hi=>m.codim.2 ((Toric16.FiniteAtlas.chart_lower m.closed _).mp hi)) _ ?_,C,cp,proper⟩
  intro f hf h
  apply dom f hf
  intro p hp
  simpa only [eval_plain _ pos] using h _ (include_chart0 hp)
end EAC.ResultI.StrictCone.Ordinary16
end
