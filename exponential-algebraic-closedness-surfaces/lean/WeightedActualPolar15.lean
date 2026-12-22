module
public import WeightedLeviTail15
public import WeightedMixedHermitian15
public import WeightedPolarCode15
public import WeightedDensityTests15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial CompactlySupportedContinuousMap
open scoped Classical ComplexConjugate CompactlySupported
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Fixed geometric inputs, not a hypothesis of matrix representability. -/
structure ThreeData (n:ℕ) (I J:Type*) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] where
  V:Set (Vec n)
  prime:ClosedPrime V
  upper:¬AtLeast V id 4
  π:Vec n→Vec 3
  closed:CycleClosed V π
  A:I→Vec n→L[ℂ]ℂ
  B:J→Vec n→L[ℂ]ℂ

abbrev TestLabel (n:ℕ):=Fin n ⊕ (Fin n×Fin n×ℚ×ℚ)
def pairLabel (i j:Fin n) (u v:ℚ):TestLabel n:=Sum.inr (i,j,u,v)
def testPoly:TestLabel n→Normal14.BP n
  | Sum.inl i=>X i
  | Sum.inr ⟨i,j,u,v⟩=>linearPoly (pairRow i j (⟨(u:ℝ),(v:ℝ)⟩:ℂ))

namespace ThreeData
def act (T:ThreeData n I J) (m:ℕ) (p q:Normal14.BP n) (f:Vec n→ℂ):ℂ:=
  leviAction T.V T.π (fun _:Fin 1=>p) (fun _:Fin 1=>q) f (wall T.A (width m)) (wall T.B (width m))
def diagVal (T:ThreeData n I J) (m:ℕ) (s:TestLabel n) (g:C_c(Vec n,ℝ)):ℝ:=(T.act m (testPoly s) (testPoly s) (realCC g)).re

theorem pair_diag (T:ThreeData n I J) (m:ℕ) (i j:Fin n) (u v:ℚ) (g:C_c(Vec n,ℝ)):
    T.diagVal m (pairLabel i j u v) g=quadReal (T.diagVal m (.inl i) g) (T.diagVal m (.inl j) g)
      (T.act m (X i) (X j) (realCC g)) (u:ℝ) (v:ℝ):=by
  let c:ℂ:=⟨(u:ℝ),(v:ℝ)⟩
  let B:=fun k l=>T.act m (X k) (X l) (realCC g)
  have e:=levi_tail_expand T.prime T.upper T.π (pairRow i j c) (pairRow i j c) (realCC g) (wall T.A (width m)) (wall T.B (width m)) (realCC_cont g) (realCC_compact g) (wall_smooth ..) (wall_smooth ..)
  change T.act m (linearPoly (pairRow i j c)) (linearPoly (pairRow i j c)) (realCC g)=∑k,∑l,(pairRow i j c (StrictCone.axis k)*conj (pairRow i j c (StrictCone.axis l)))*B k l at e
  rw [show (∑k,∑l,(pairRow i j c (StrictCone.axis k)*conj (pairRow i j c (StrictCone.axis l)))*B k l)=_ from hermitian_pair_sum i j c B] at e
  have hr:conj (B i j)=B j i:=mixed_real_conj T.prime T.upper T.π (fun _:Fin 1=>X i) (fun _=>X j) g g.continuous g.hasCompactSupport T.A T.B (width_pos _) (width_pos _)
  rw [←hr] at e
  exact (congrArg Complex.re e).trans (pair_quad_re (B i i) (B j j) (B i j) _ _)

theorem std_bank (T:ThreeData n I J) (U:Ultrafilter ℕ) (late:(U:Filter ℕ)≤atTop):
    ∃μ:Measure (Vec n),IsFiniteMeasure μ ∧ ∃D:TestLabel n→Vec n→ℝ,
       (∀s,Measurable (D s)) ∧ (∀s x,0≤D s x) ∧ (∀s,LocallyIntegrable (D s) μ) ∧
       ∀s g,Tendsto (fun m=>T.diagVal m s g) U (𝓝 (∫x,D s x*g x ∂μ)):=by
  have obs (s:TestLabel n):=diagonal_measure T.prime T.upper T.π T.closed (fun _:Fin 1=>testPoly s) T.A T.B U late
  choose ν _ fin vals _ using obs
  obtain ⟨μ,uf,D,dm,dp,dl,int,_⟩:=countable_measure_densities ν fin
  refine ⟨μ,uf,D,dm,dp,dl,fun s g=>?_⟩
  rw [int];exact vals s g
end ThreeData
end EAC.ResultI.Weighted15.Fan
end
