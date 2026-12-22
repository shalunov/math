module
public import RelativeResidueGate14
@[expose] public section
noncomputable section
open Set Matrix Module
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
variable {n k r m : ℕ} {L : Type} [Field L] [Algebra ℂ L]

def fieldSum {L : Type} [Field L] (a : Row n) (z : Fin n → L) : L :=
  ∑ i, (a i : L) * z i
def fieldMap {L : Type} [Field L] (A : Rows k n) (z : Fin n → L) : Fin k → L :=
  fun j => fieldSum (A j) z
def constantLine (L : Type) [Field L] [Algebra ℂ L] : Submodule ℂ L := LinearMap.range (Algebra.linearMap ℂ L)
def classes (z : Fin n → L) (i : Fin n) : L ⧸ constantLine L := (constantLine L).mkQ (z i)
def residueLattice (z : Fin n → L) := Submodule.span ℤ (range (classes z))

theorem class_sum (a : Row n) (z : Fin n → L) :
    (constantLine L).mkQ (fieldSum a z) = ∑ i, a i • classes z i := by
  unfold fieldSum classes
  simp only [← zsmul_eq_mul,map_sum,map_zsmul]

theorem class_zero (t : L) : (constantLine L).mkQ t = 0 ↔ ∃ c : ℂ, algebraMap ℂ L c = t := by
  exact Submodule.Quotient.mk_eq_zero (constantLine L)

structure ResidueSplit (z : Fin n → L) (x : Fin r → L) (D : Rows n r) (S : Rows r n) (b : Vec n) : Prop where
  id : S*D = 1
  offset : addMap S b = 0
  rep : ∀ i, algebraMap ℂ L (b i) + fieldSum (D i) x = z i
  free : ∀ a : Row r, ∀c : ℂ, fieldSum a x = algebraMap ℂ L c → a = 0
  chosen : x = fieldMap S z

/-- Integral basis of the saturated lattice of specialized additive values
modulo the entire complex constant field. Newly constant long characters are
retained; no lower bound on their length is imposed by the choice of quotient. -/
theorem choose_residue_split (z : Fin n → L) :
    ∃ (r : ℕ) (x : Fin r → L) (D : Rows n r) (S : Rows r n) (b : Vec n), ResidueSplit z x D S b := by
  classical
  let U := residueLattice z
  let _ : Module.Finite ℤ U := Module.Finite.iff_fg.mpr (Submodule.fg_span (finite_range (classes z)))
  let _ : Module.IsTorsionFree ℤ (L ⧸ constantLine L) := Module.IsTorsionFree.trans ℂ
  let B := Module.finBasis ℤ U
  let r := finrank ℤ U
  let v (i : Fin n) : U := ⟨classes z i,Submodule.subset_span (mem_range_self i)⟩
  have h (i : Fin r) : ∃ a : Row n, ∑ j, a j • classes z j = (B i).val :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (B i).property
  choose S' hS using h
  let S : Rows r n := S'
  let D : Rows n r := fun i j => B.repr (v i) j
  let x := fieldMap S z
  have ex (i : Fin r) : classes x i = (B i).val := (class_sum (S i) z).trans (hS i)
  have expand (a : Row r) : (constantLine L).mkQ (fieldSum a x) = (∑ j, a j • B j : U).val := by
    rw [class_sum]
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,ex]
  have free (a : Row r) (c : ℂ) (hc : fieldSum a x = algebraMap ℂ L c) : a = 0 := by
    have zero : (∑ j, a j • B j : U) = 0 := Subtype.ext ((expand a).symm.trans ((class_zero _).mpr ⟨c,hc.symm⟩))
    exact funext (Fintype.linearIndependent_iff.mp B.linearIndependent a zero)
  have drep (i : Fin n) : (constantLine L).mkQ (fieldSum (D i) x) = classes z i :=
    (expand (D i)).trans (congrArg Subtype.val (B.sum_repr (v i)))
  have diff (i : Fin n) : ∃ c : ℂ, algebraMap ℂ L c = z i - fieldSum (D i) x := by
    apply (class_zero _).mp
    rw [map_sub,drep]
    exact sub_self _
  choose b hb using diff
  have liftS (i : Fin r) : (∑ j, (S i j) • v j : U) = B i := by
    apply Subtype.ext
    simpa [Submodule.coe_sum,Submodule.coe_smul_of_tower,v] using hS i
  have idmat : S*D=1 := by
    ext i j
    have eqr := congrArg (fun w : U => B.repr w j) (liftS i)
    rw [Matrix.mul_apply,Matrix.one_apply]
    simpa [D,Finsupp.single_apply] using eqr
  refine ⟨r,x,D,S,b,idmat,?_,fun i => by rw [hb];ring,free,rfl⟩
  funext i
  apply (algebraMap ℂ L).injective
  change algebraMap ℂ L (∑ j, (S i j:ℂ)* b j) = algebraMap ℂ L 0
  simp only [map_sum,map_mul,map_intCast,map_zero,hb,mul_sub,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  change x i = _
  calc x i = ∑ l, ((S*D) i l : L) * x l := by rw [idmat];simp [Matrix.one_apply]
       _ = ∑ j, (S i j : L)*fieldSum (D j) x := by
          simp only [Matrix.mul_apply,Int.cast_sum,Int.cast_mul,Finset.sum_mul,fieldSum,Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro l _
          ring
end EAC.ResultI.Count.HP.Path.Relative
end
