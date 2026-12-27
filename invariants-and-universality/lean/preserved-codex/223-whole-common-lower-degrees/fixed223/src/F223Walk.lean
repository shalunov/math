import F223Rows
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}

/-- A colored edge either appends its color or cancels it. Repeated
colors at the tip give a loop for that color only. The loops avoid any
assumption that a given internal numeral is a reduced word. -/
def Tip (a i : N M) := i ≠ 0 ∧ hi (pred i) = a
def walk (a i : N M) :=
  if Tip a i then if Tip a (lo (pred i)) then i else lo (pred i)
  else S (cp i a)

theorem walk_twice (a i : N M) : walk a (walk a i) = i := by
  have t (j : N M) : Tip a (S (cp j a)) := ⟨sn _,by rw [pred_s,hi_cp]⟩
  by_cases e : Tip a i
  · by_cases k : Tip a (lo (pred i))
    · have l : walk a i = i := by rw [walk,ite_eq_left e,ite_eq_left k]
      rw [l,l]
    have l : walk a i = lo (pred i) := by rw [walk,ite_eq_left e,ite_eq_right k]
    rw [l,walk,ite_eq_right k,← e.2,unpair]
    obtain ⟨j,rfl⟩ := (casesN i).resolve_left e.1
    rw [pred_s]
  have l : walk a i = S (cp i a) := ite_eq_right e
  rw [l,walk,ite_eq_left (t _),pred_s,lo_cp,ite_eq_right e]

theorem grows {a i : N M} (e : ¬Tip a i) : i < walk a i := by
  rw [walk,ite_eq_right e]
  exact ltS.mpr (cpL _ _)

theorem walk_test (a : N M) (u : Computes o p) : Tests o (fun i => Tip a (p i)) :=
  (Tests.zero u).not.and (Tests.eq u.prev.right (Computes.kon a))

theorem choose_number {P : N M → Prop} (e : Tests o P)
    (u : Computes o p) (v : Computes o q) :
    Computes o (fun i => if P i then p i else q i) := by
  apply (Computes.ifz e u v).cong
  intro i; by_cases h : P i <;> simp [h,nz]

theorem walk_computable (a : N M) (h : Computes o p) :
    Computes o (fun i => walk a (p i)) :=
  choose_number (walk_test a h) (choose_number (walk_test a h.prev.left) h h.prev.left)
    (h.pair (Computes.kon a)).succ

theorem walkD {a i : Γ → N M} (v : Num A a) (j : Num A i) :
    Num A (fun x => walk (a x) (i x)) := by
  have tip {k : Γ → N M} (z : Num A k) : D A (fun x => Tip (a x) (k x)) :=
    ((z.eq (Num.const 0)).neg.and (z.pred.hi.eq v))
  exact Num.cond (tip j) (Num.cond (tip j.pred.lo) j j.pred.lo) (j.cp v).s

def jump (a i : N M) := cp (upRow (lo i)) (walk a (hi i))
def backJump (a i : N M) := cp (downRow (lo i)) (walk a (hi i))

theorem jump_inverses (a i : N M) :
    backJump a (jump a i) = i ∧ jump a (backJump a i) = i := by
  simp only [jump,backJump,lo_cp,hi_cp,walk_twice,(row_inverses _).1,
    (row_inverses _).2,unpair,and_self]

theorem jump_computable (o : Fn M) (a : N M) :
    Computes o (jump a) ∧ Computes o (backJump a) :=
  ⟨((rows_computable o).1.ap Computes.ident.left).pair (walk_computable a Computes.ident.right),
   ((rows_computable o).2.ap Computes.ident.left).pair (walk_computable a Computes.ident.right)⟩

def motion (a : N M) (r : Real M) := Reindex (jump a) r

theorem signals (M : Model.{u}) : Signals M motion := by
  intro Γ A i r j b
  apply reindexD (f:=fun t => jump (i t)) _ b
  let k := Num.norm (V.last A)
  exact (((FnV.fixed (rows_computable (fun _ : N M => 0)).1.1).call k.lo).cp (walkD j.up k.hi))

theorem shifts (x : Real M) (m : N M) : Shifts x m motion := by
  refine ⟨upRow,(rows_computable (bit x)).1.1,up_even,fun a _ =>
    ⟨jump a,backJump a,tag 0,(jump_computable _ _).1,(jump_computable _ _).2,
      fun i => (jump_inverses a i).1,fun i => (jump_inverses a i).2,
      tag_le 0 x,fun _ => lo_cp _ _,fun r => ?_⟩⟩
  apply Real.by_bit
  intro i
  exact (zero_bit (x:=motion a r) (y:=tag 0) (i:=i)
    (by rw [tag_bit,ite_eq_right (lt0 _)])).symm

/-- Two different colors cannot both fail to increase the column.
This holds at a largest column of any nonempty internally finite support. -/
theorem one_exception {a b i : N M} (h : hi (jump a i) ≤ hi i)
    (g : hi (jump b i) ≤ hi i) : a = b := by
  rw [jump,hi_cp] at h g
  have u : Tip a (hi i) := byContradiction fun e => nlt h (grows e)
  have v : Tip b (hi i) := byContradiction fun e => nlt g (grows e)
  exact u.2.symm.trans v.2

end IU223FO.Fixed
