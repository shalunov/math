module
public import StrictPrincipalDense14
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas
@[expose] public section
noncomputable section
open Set Filter Topology OnePoint Bornology
namespace EAC.ResultI.Toric16
variable {n:ℕ}

abbrev Line := OnePoint ℂ
def swap : Line → Line
  | Option.none => ↑(0:ℂ)
  | Option.some z => if z=0 then ∞ else ↑z⁻¹

@[simp] theorem swap_inf : swap ∞=(↑(0:ℂ):Line) := rfl
@[simp] theorem swap_zero : swap (↑(0:ℂ):Line)=∞ := by simp [swap]
theorem swap_ne {z:ℂ} (nz:z≠0):swap (↑z:Line)=↑z⁻¹:=by simp [swap,nz]
theorem swap_twice : Function.Involutive swap := by
  intro z;cases z using OnePoint.rec with
  | infty=>simp
  | coe z=>by_cases hz:z=0
           · subst z;simp
           rw [swap_ne hz,swap_ne (inv_ne_zero hz),inv_inv]

theorem swap_cont : Continuous swap := by
  apply continuous_iff_continuousAt.mpr
  intro z;cases z using OnePoint.rec with
  | infty=>
    apply OnePoint.continuousAt_infty'.mpr
    rw [coclosedCompact_eq_cocompact,←Metric.cobounded_eq_cocompact,swap_inf]
    have h:=OnePoint.continuous_coe.continuousAt.tendsto.comp (tendsto_inv₀_cobounded (α:=ℂ))
    apply h.congr'
    filter_upwards [Metric.tendsto_dist_right_cobounded_atTop (0:ℂ)|>.eventually (eventually_gt_atTop 0)] with w hw
    exact (swap_ne (dist_pos.mp hw)).symm
  | coe z=>
    apply OnePoint.continuousAt_coe.mpr
    by_cases nz:z=0
    · subst z;rw [continuousAt_iff_punctured_nhds]
      change Tendsto (swap∘(↑)) (𝓝[≠](0:ℂ)) (𝓝 (swap ↑(0:ℂ)))
      rw [swap_zero]
      have co:=OnePoint.tendsto_coe_infty (X:=ℂ)
      rw [coclosedCompact_eq_cocompact,←Metric.cobounded_eq_cocompact] at co
      apply (co.comp tendsto_inv₀_nhdsNE_zero).congr'
      filter_upwards [self_mem_nhdsWithin] with w hw;exact (swap_ne hw).symm
    have h:=OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ nz)
    apply h.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds nz] with w hw
    exact swap_ne hw

def chart (b:Bool) : ℂ→Line := if b then swap∘(↑) else (↑)
def invert : Line ≃ₜ Line where
  toFun:=swap
  invFun:=swap
  left_inv:=swap_twice
  right_inv:=swap_twice
  continuous_toFun:=swap_cont
  continuous_invFun:=swap_cont
theorem chart_open (b:Bool): Topology.IsOpenEmbedding (chart b) := by
  cases b
  · exact OnePoint.isOpenEmbedding_coe
  exact invert.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

def cubeChart (s:Fin n→Bool) (u:Vec n) (i:Fin n) := chart (s i) (u i)
theorem cube_open (s:Fin n→Bool):Topology.IsOpenEmbedding (cubeChart s) :=
  Topology.IsOpenEmbedding.piMap (fun i=>chart_open (s i))
def flip (s:Fin n→Bool) (u:Vec n) (i:Fin n):ℂ := if s i then (u i)⁻¹ else u i
theorem flip_twice (s:Fin n→Bool) (u:Vec n):flip s (flip s u)=u := by
  funext i;cases e:s i <;> simp [flip,e]
theorem flip_torus (s:Fin n→Bool) {u:Vec n} (ht:Torus u) : Torus (flip s u) := by
  intro i;cases e:s i <;>simp [flip,e,ht i]
def embed (u:Vec n) (i:Fin n):Line:=↑(u i)
theorem cube_torus (s:Fin n→Bool) {u:Vec n} (ht:Torus u):cubeChart s (flip s u)=embed u := by
  funext i;cases e:s i <;> simp [cubeChart,chart,flip,embed,e,swap_ne,ht i]

/-- Honest projective-line product compactification, retaining each original
torus coordinate as the corresponding global P¹-coordinate map. -/
def compactify (Y:Set (Vec n)) : Set (Fin n→Line) := closure (embed '' Y)
theorem compactify_compact (Y:Set (Vec n)):IsCompact (compactify Y):=isClosed_closure.isCompact
theorem chart_eq (s:Fin n→Bool) {Y:Set (Vec n)} (ht:∀u∈Y,Torus u) :
    cubeChart s ⁻¹' compactify Y=closure (flip s '' Y) := by
  rw [compactify,(cube_open s).isOpenMap.preimage_closure_eq_closure_preimage (cube_open s).continuous]
  congr 1;ext v;constructor
  · rintro ⟨u,hu,eq⟩;exact ⟨u,hu,(cube_open s).injective ((cube_torus s (ht _ hu)).trans eq)⟩
  rintro ⟨u,hu,rfl⟩;exact ⟨u,hu,(cube_torus s (ht _ hu)).symm⟩

end EAC.ResultI.Toric16
end
