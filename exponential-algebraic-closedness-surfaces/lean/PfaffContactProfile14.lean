module
public import PfaffCompactBank14
public import FiniteSmoothLocus14
public import MinorFormula14
public import ImageTwo14
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
open EAC.ResultI.Count.HP.Uniform Uniform.Minor14 Uniform.SurfaceCount Uniform.Generic14 Uniform.SurfaceSigns Uniform.Tame14
variable {I J L:Type} {d p m k:ℕ}

def pullRow (t:TConstraint I d) (g:(I→ℝ)→Space p→Space d) (q:I→ℝ) (v:Space p) (i:Fin p) :=
  ∑j,readPoly (t.row j) q (g q v)*delta i (fun w=>g q w j) v

theorem pullRow_graph (t:TConstraint I d) {g:(I→ℝ)→Space p→Space d}
    (hg:∀j,SliceGraph false (fun q w=>g q w j)) (i:Fin p) :
    SliceGraph false (fun q v=>pullRow t g q v i) := by
  apply graph_sum
  intro j
  apply graph_combine (comp_graph hg (read_graph (t.row j))) (deltaForm (f:=fun q w=>g q w j) (hg j) i)
  intro α U a b ha hb;simpa only [T,Complex.ofReal_mul] using ha.mul hb

theorem integral_smooth (t:Constraint d) (N:ℕ) : ContDiff ℝ N t.integral := by
  cases t with
  | polynomial P=>exact Lift14.poly_smooth P N
  | leaf e u v=>cases e
                · exact (Lift14.poly_smooth v N).sub (Real.contDiff_arctan.comp (Lift14.poly_smooth u N))
                exact ((Lift14.poly_smooth v N).mul (Real.contDiff_exp.comp (Lift14.poly_smooth u N).neg)).sub contDiff_const

theorem pullRow_true (t:TConstraint I d) (g:(I→ℝ)→Space p→Space d) (q:I→ℝ) (v:Space p)
    (hg:DifferentiableAt ℝ (g q) v) (i:Fin p) :
    SurfaceSigns.part ((t.instanceAt q).integral∘g q) v i=(t.instanceAt q).factor (g q v)*pullRow t g q v i := by
  let c:=Lift14.line v (axis i)
  let T:=t.instanceAt q
  have c0:c 0=v:=Lift14.line0 ..
  have dg:=(c0.symm ▸ hg.hasFDerivAt : HasFDerivAt (g q) (fderiv ℝ (g q) v) (c 0)).comp_hasDerivAt 0 (Lift14.line_d v (axis i))
  have ref:=T.primitive dg
  have hd: DifferentiableAt ℝ (T.integral∘g q) v:=(integral_smooth T 1).differentiable (by simp) _ |>.comp v hg
  have alt:=(c0.symm ▸ hd.hasFDerivAt : HasFDerivAt (T.integral∘g q) (fderiv ℝ (T.integral∘g q) v) (c 0)).comp_hasDerivAt 0 (Lift14.line_d v (axis i))
  have eq:=alt.unique ref
  change _=T.factor (g q v)*_
  simp only [Function.comp_apply,c0] at eq
  change _=T.factor (g q v)*pairing T.row (g q v) (fderiv ℝ (g q) v (axis i)) at eq
  rw [show SurfaceSigns.part (T.integral∘g q) v i=_ from eq]
  congr 1;apply Finset.sum_congr rfl;intro j _
  change _=MvPolynomial.eval _ (specialise _ _)*_
  rw [t.row_at,delta_eq_part (differentiableAt_pi.mp hg j),SurfaceSigns.part,fderiv_apply hg j];rfl

/-- Finite polynomial test for the linear independence of any selected row list.
It works also at empty matrices and for arbitrary repeated rows. -/
theorem gram_test (A:Matrix (Fin k) (Fin p) ℝ) :
    (A*A.transpose).det≠0 ↔ LinearIndependent ℝ A.row := by
  rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_surjective_iff_isUnit,
    Matrix.mulVec_surjective_iff_rank_eq_card,Matrix.rank_self_mul_transpose,Matrix.rank_eq_finrank_span_row,
    linearIndependent_iff_card_eq_finrank_span]
  exact eq_comm

def minorGram (B:J→(I→ℝ)→Space p→Space p) (s:Fin k→J) (q:I→ℝ) (x:Space p) :=
  let A:Matrix (Fin k) (Fin p) ℝ:=fun i j=>B (s i) q x j
  (A*A.transpose).det

theorem gram_graph (B:J→(I→ℝ)→Space p→Space p)
    (h:∀j l,SliceGraph false (fun q x=>B j q x l)) (s:Fin k→J) :
    SliceGraph false (minorGram B s) := by
  classical
  have mul {f g:(I→ℝ)→Space p→ℝ} (hf:SliceGraph false f) (hg:SliceGraph false g) :
      SliceGraph false (fun q v=>f q v*g q v) := by
    apply graph_combine hf hg
    intro α U a b ha hb;simpa only [T,Complex.ofReal_mul] using ha.mul hb
  have eq (q:I→ℝ) (x:Space p):minorGram B s q x =
      ∑σ:Equiv.Perm (Fin k),((Equiv.Perm.sign σ:ℤ):ℝ)*∏i,∑l,B (s (σ i)) q x l*B (s i) q x l := by
    rw [minorGram,Matrix.det_apply'];rfl
  simp_rw [show minorGram B s=fun q x=>_ from funext fun q=>funext fun x=>eq q x]
  apply graph_sum;intro σ;apply mul (graph_const _)
  apply graph_prod;intro i;apply graph_sum;intro j
  exact mul (f:=fun q x=>B (s (σ i)) q x j) (g:=fun q x=>B (s i) q x j) (h _ _) (h _ _)

/-- The same rank profile can be read from the contact rows without introducing
transcendental tests: row scalings of actual differentials never vanish. -/
theorem li_pull_iff (Q:J→TConstraint I d) (g:(I→ℝ)→Space p→Space d) (q:I→ℝ)
    (v:Space p) (hg:DifferentiableAt ℝ (g q) v) :
    LinearIndependent ℝ (fun j=>SurfaceSigns.part (((Q j).instanceAt q).integral∘g q) v) ↔
    LinearIndependent ℝ (fun j=>pullRow (Q j) g q v) := by
  let unit (j:J) : ℝˣ:=Units.mk0 _ (((Q j).instanceAt q).factor_ne (g q v))
  have eq : (fun j=>SurfaceSigns.part (((Q j).instanceAt q).integral∘g q) v) =
      fun j=>unit j • pullRow (Q j) g q v := by
    funext j i;exact pullRow_true (Q j) g q v hg i 
  rw [eq];exact LinearIndependent.units_smul_iff _ _

/-- Finite testing of a whole rectangular row bank suffices to know the true
linear-algebraic rank of every arbitrarily selected finite subbank. -/
theorem rank_of_tests [Fintype L] (U V:J→Space p) (f:L→J)
    (h:∀ (k:Fin (p+1)) (t:Fin k.val→J), LinearIndependent ℝ (U∘t) ↔ LinearIndependent ℝ (V∘t)) :
    Module.finrank ℝ (Submodule.span ℝ (range (U∘f)))=Module.finrank ℝ (Submodule.span ℝ (range (V∘f))) := by
  classical
  have one (A B:J→Space p) (pass:∀ (k:Fin (p+1)) (t:Fin k.val→J),
      LinearIndependent ℝ (A∘t)→LinearIndependent ℝ (B∘t)) :
      Module.finrank ℝ (Submodule.span ℝ (range (A∘f)))≤Module.finrank ℝ (Submodule.span ℝ (range (B∘f))) := by
    let r:=Module.finrank ℝ (Submodule.span ℝ (range (A∘f)))
    have cap:r≤p:=by simpa using (Submodule.finrank_le (Submodule.span ℝ (range (A∘f))))
    obtain ⟨a,mem,_,li⟩:=Submodule.exists_fun_fin_finrank_span_eq ℝ (range (A∘f))
    choose ids eq using mem
    have e:(A∘f∘ids)=a:=funext eq
    have moved:=pass ⟨r,by omega⟩ (f∘ids) (e.symm ▸ li)
    have le:=Submodule.finrank_mono (Submodule.span_mono (R:=ℝ) (show range (B∘f∘ids)⊆range (B∘f) from fun _ ⟨i,hi⟩=>⟨ids i,hi⟩))
    change Module.finrank ℝ (Submodule.span ℝ (range (B∘f∘ids)))≤_ at le
    rw [finrank_span_eq_card moved,Fintype.card_fin] at le;exact le
  exact le_antisymm (one _ _ fun k t=>(h k t).mp) (one _ _ fun k t=>(h k t).mpr)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
end
