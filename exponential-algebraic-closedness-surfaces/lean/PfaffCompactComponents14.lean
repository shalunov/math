module
public import PfaffWells14
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Lift14
variable {I J : Type} {d:ℕ}
def zeros (e f:Bool) (a b:ParamPoly I d) (P:J→ParamPoly I (d+2)) (q:I→ℝ) :=
  {x | ∀j,energy e f (specialise q a) (specialise q b) (specialise q (P j)) x=0}
theorem compact_components [Fintype I] [Fintype J] (e f:Bool) (a b:ParamPoly I d) (P:J→ParamPoly I (d+2)) :
    ∃K,∀q, IsCompact (zeros e f a b P q) → PieceCover K (zeros e f a b P q) := by
  let H := ∑j,(P j)^2
  obtain ⟨K,cap⟩ := grad_count e f a b H
  refine ⟨K,fun q cp=>cover_of_components ?_⟩
  let A:=specialise q a
  let B:=specialise q b
  let W:=specialise q H
  let G:=fun j=>energy e f A B (specialise q (P j))
  let E:=energy e f A B W
  have expand (x:Space d) : E x=∑j,(G j x)^2 := by simp only [E,G,W,H,energy,map_sum,map_pow]
  have nonneg (x:Space d) : 0≤E x := expand x ▸ Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have eq : zeros e f a b P q = {x|E x=0} := by
    ext x;change (∀j,G j x=0) ↔ E x=0
    rw [expand];constructor
    · intro h;simp [h]
    intro zero j
    have le : (G j x)^2≤0 := zero ▸ Finset.single_le_sum (fun k _=>sq_nonneg (G k x)) (Finset.mem_univ j)
    nlinarith [sq_nonneg (G j x)]
  rw [eq] at cp ⊢
  exact component_of_regular E ((energy_sm _ _ _ _ _ 1).differentiable (by simp)) (grad_diff e f A B W) (cap q) nonneg cp

def normP {R : Type} [CommRing R] (n:ℕ) : MvPolynomial (Fin n) R := ∑i,(X i)^2
def norm2 (x:Space d) := ∑i,(x i)^2
theorem norm_read (x:Space d) : eval x (normP d)=norm2 x := by simp [normP,norm2]
theorem norm_compact (R:ℝ) : IsCompact {x:Space d|norm2 x=R} := by
  have cc : Continuous (norm2 (d:=d)) := by unfold norm2;fun_prop
  apply (isCompact_closedBall (0:Space d) (|R|+1)).of_isClosed_subset (isClosed_eq cc continuous_const)
  intro x hx
  change norm2 x=R at hx
  rw [mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have h : (x i)^2≤R := hx ▸ Finset.single_le_sum (fun k _=>sq_nonneg (x k)) (Finset.mem_univ i)
  change |x i|≤|R|+1
  nlinarith [sq_abs (x i),sq_nonneg (|x i|-1),le_abs_self R,abs_nonneg R]
def dropidx : Fin (d+2)→Fin ((d+1)+2) := Fin.cons 0 (Fin.cons (0:Fin ((d+1)+1)).succ (fun i=>(idx i.succ)))
def liftA (p:ParamPoly I d) : ParamPoly (Option I) (d+1) := MvPolynomial.map (rename some).toRingHom (rename Fin.succ p)
def liftP (p:ParamPoly I (d+2)) : ParamPoly (Option I) ((d+1)+2) := MvPolynomial.map (rename some).toRingHom (rename dropidx p)
def time (q:I→ℝ) (r:ℝ) : Option I→ℝ := Option.elim' r q
theorem some_at {n:ℕ} (p:ParamPoly I n) (q:I→ℝ) (r:ℝ) :
    specialise (time q r) (MvPolynomial.map (rename some).toRingHom p)=specialise q p := by
  unfold specialise;rw [MvPolynomial.map_map];congr 1;ext s <;> simp [time]
theorem liftA_at (p:ParamPoly I d) (q:I→ℝ) (r:ℝ) : specialise (time q r) (liftA p)=rename Fin.succ (specialise q p) := by
  rw [liftA,some_at];exact map_rename _ _ _
theorem liftP_at (p:ParamPoly I (d+2)) (q:I→ℝ) (r:ℝ) : specialise (time q r) (liftP p)=rename dropidx (specialise q p) := by
  rw [liftP,some_at];exact map_rename _ _ _
def clipped (P:J→ParamPoly I (d+2)) : Option J→ParamPoly (Option I) ((d+1)+2)
  | none=>up (normP (R:=MvPolynomial (Option I) ℝ) (d+1)-C (X (none:Option I)))
  | some j=>liftP (P j)
theorem clip_eq (e f:Bool) (a b:ParamPoly I d) (P:J→ParamPoly I (d+2)) (q:I→ℝ) (r:ℝ) :
    zeros e f (liftA a) (liftA b) (clipped P) (time q r) =
    {z:Space (d+1)|norm2 z=r ∧ Fin.tail z∈zeros e f a b P q} := by
  ext z
  let A:=specialise q a
  let B:=specialise q b
  let Z:=graph e f (rename Fin.succ A) (rename Fin.succ B) z
  have reg : Z ∘ dropidx=graph e f A B (Fin.tail z) := by
    funext j;cases j using Fin.cases with
    | zero=>change value _ (eval z (rename _ A))=_;rw [eval_rename];rfl
    | succ i=>cases i using Fin.cases with
      | zero=>change value _ (eval z (rename _ B))=_;rw [eval_rename];rfl
      | succ i=>rfl
  have n : eval Z (specialise (time q r) (clipped P none))=norm2 z-r := by
    simp only [clipped,up_at,eval_up];change eval z (specialise (time q r) (normP (d+1)-C (X (none:Option I))))=norm2 z-r
    simp [normP,norm2,specialise,time]
  have j (i:J):eval Z (specialise (time q r) (clipped P (some i)))=energy e f A B (specialise q (P i)) (Fin.tail z) := by
    change eval Z (specialise _ (liftP _))=_;rw [liftP_at,eval_rename,reg];rfl
  simp only [zeros,mem_setOf_eq,energy,liftA_at]
  change (∀i,eval Z (specialise (time q r) (clipped P i))=0) ↔ norm2 z=r ∧ ∀i,energy e f A B (specialise q (P i)) (Fin.tail z)=0
  constructor
  · intro h;exact ⟨sub_eq_zero.mp (n ▸ h none),fun i=>(j i) ▸ h (some i)⟩
  rintro ⟨hn,hj⟩ (_|i)
  · rw [n,hn,sub_self]
  rw [j,hj]
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Lift14
end
