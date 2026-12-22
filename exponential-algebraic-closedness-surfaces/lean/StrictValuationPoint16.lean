module
public import StrictRationalRootRate16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14
variable {n:ℕ} {I:Fin n→Type} [∀i,Fintype (I i)] [∀i,Nonempty (I i)]
/-- A rational weight and a nonzero leading tuple for a simultaneous
finite algebraic point, including an arbitrary (not necessarily analytic)
choice of a root on each fibre. Scales are shared by all coordinates. -/
theorem multiroot_weight (e:∀i,I i→ℕ) (ei:∀i,Function.Injective (e i)) (a:∀i,I i→ℤ)
    (g:ℕ→∀i,I i→ℂ) (gn:∀j i h,g j i h≠0) (y:ℕ→Vec n) (yt:∀j,Torus (y j)) (t:ℕ→ℝ)
    (B:ℝ) (bp:0≤B) (oc:∀j i h,|Real.log ‖g j i h‖-t j*(a i h:ℝ)|≤B)
    (rel:∀j i,∑h,g j i h*(y j i)^(e i h)=0):
    ∃w:Fin n→ℚ,∃φ:ℕ→ℕ,Tendsto φ atTop atTop∧∃z:Vec n,Torus z∧
        Tendsto (fun j i=>(Real.exp (-t (φ j)*(w i:ℝ)):ℂ)*y (φ j) i) atTop (𝓝 z):=by
  classical
  let Code:=∀i:Fin n,I i×I i
  let wt (s:Code)(i:Fin n):ℚ:=newtonRate (a i) (e i) (s i).1 (s i).2
  let Mg(i:Fin n):ℝ:=2*B+Real.log (Fintype.card (I i))
  have pick(j:ℕ):∃s:Code,∀i,|Real.log ‖y j i‖-t j*(wt s i:ℝ)|≤Mg i:=by
    choose k l _ h using fun i=>newton_root_bound (a i) (e i) (ei i) (g j i) (gn j i) (y j i) (yt j i) (t j) B bp (oc j i) (rel j i)
    exact ⟨fun i=>(k i,l i),h⟩
  let T:Finset Code:=Finset.univ
  obtain ⟨s,_,fr⟩:=T.finite_toSet.frequently_exists.mp (show ∃ᶠ j:ℕ in atTop,∃s∈(↑T:Set Code),∀i,|Real.log ‖y j i‖-t j*(wt s i:ℝ)|≤Mg i from .of_forall (fun j=>by obtain ⟨s,h⟩:=pick j;exact ⟨s,Finset.mem_univ _,h⟩))
  choose φ ge val using fun k:ℕ=>frequently_atTop.mp fr k
  have top:Tendsto φ atTop atTop:=tendsto_atTop_mono ge tendsto_id
  let z(j:ℕ)(i:Fin n):ℂ:=(Real.exp (-t (φ j)*(wt s i:ℝ)):ℂ)*y (φ j) i
  have nz(j i):z j i≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (yt (φ j) i)
  have eq(j i):Real.log ‖z j i‖=Real.log ‖y (φ j) i‖-t (φ j)*(wt s i:ℝ):=by
    dsimp only [z];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr (yt (φ j) i)),Real.log_exp];ring
  let M:=∑i,|Mg i|
  have bound(j i):|Real.log ‖z j i‖|≤M:=by
    rw [eq];exact (val j i).trans ((le_abs_self _).trans (Finset.single_le_sum (fun j _=>abs_nonneg (Mg j)) (Finset.mem_univ i)))
  have ann(j):∀i,Real.exp (-M)≤‖z j i‖ ∧ ‖z j i‖≤Real.exp M:=fun i=>
    ⟨(Real.le_log_iff_exp_le (norm_pos_iff.mpr (nz j i))).mp (abs_le.mp (bound j i)).1,
     (Real.log_le_iff_le_exp (norm_pos_iff.mpr (nz j i))).mp (abs_le.mp (bound j i)).2⟩
  obtain ⟨v,hv,ψ,mono,lim⟩:=(compact_log_annulus (n:=n) M).tendsto_subseq ann
  exact ⟨wt s,φ∘ψ,top.comp mono.tendsto_atTop,v,fun i=>norm_ne_zero_iff.mp (ne_of_gt ((Real.exp_pos _).trans_le (hv i).1)),lim⟩
end EAC.ResultI.Phase15
end

