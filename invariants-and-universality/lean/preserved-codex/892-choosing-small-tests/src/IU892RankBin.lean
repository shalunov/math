import IU892BinaryExpansion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
namespace IU892Transfer
open IU.SmallTests
open IU823FO (N S plus)
open IU821FO (pow pow_pos)
universe u
variable {X : Type u} [L.Structure X] {w r s : X}
variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw

def Bin (r : X) (i j : N B) := Get r i.v j.v ∧ ¬ Get r (S i).v j.v

theorem unit_le (u : UnitCut r w) {i j m n : N B} (j0 : 0 < j)
    (h : times i n ≤ times m j) (g : Get r m.v n.v) : Get r i.v j.v := by
  obtain ⟨p,q,t,l⟩ := u.2.2 _ _ g
  obtain ⟨pw,qw,_⟩ := (u.record t).1
  let P : N B := ⟨p,pw⟩
  let Q : N B := ⟨q,qw⟩
  exact u.2.1 _ _ _ _ (rat Z hw i j j0) t
    ((rat_cmp Z hw i j P Q).mpr (time_cross j0 h ((rat_cmp Z hw m n P Q).mp l)))

theorem unit_double (u : UnitCut r w) (a n : N B) :
    Get r (plus a a).v (pow (S n)).v ↔ Get r a.v (pow n).v := by
  have eq : times (plus a a) (pow n) = times a (pow (S n)) := by
    rw [times_plus,show pow (S n) = plus (pow n) (pow n) from IU821FO.stretch_s _ _,times_right]
  exact ⟨unit_le Z hw u (pow_pos _) (.inl eq.symm),unit_le Z hw u (pow_pos _) (.inl eq)⟩

section
open IU823FO IU821FO
theorem bin_loop {M : Model.{u}} (R : M.obj) (t : M.atPair R (0 : N M).v (1 : N M).v)
    (z : ¬ M.atPair R (1 : N M).v (1 : N M).v)
    (scale : ∀ a i : N M, M.atPair R (plus a a).v (pow (S i)).v ↔ M.atPair R a.v (pow i).v)
    (n : N M) :
    M.atPair R (rank R n).v (pow n).v ∧ ¬ M.atPair R (S (rank R n)).v (pow n).v := by
  refine IU823FO.D.ind (r:=fun i : N M =>
    M.atPair R (rank R i).v (pow i).v ∧ ¬ M.atPair R (S (rank R i)).v (pow i).v)
    ?_ ?_ ?_ n
  · let i := Num.norm (V.root M)
    let j := rankD (V.const R) i
    let p := (stretchD (Num.const 1) i).v
    exact ((j.v.ord p).mem (V.const R)).and (((j.s.v.ord p).mem (V.const R)).neg)
  · rw [rank_zero,show pow (M:=M) 0 = 1 from stretch_zero _]
    exact ⟨t,z⟩
  · intro i ih
    have low := (scale (rank R i) i).mpr ih.1
    have top := mt (scale (S (rank R i)) i).mp ih.2
    rw [sp,ps] at top
    rw [rank_s]
    unfold halve
    split
    next h => exact ⟨h,top⟩
    next h => exact ⟨low,h⟩
end

theorem rank_bin (u : UnitCut r w) (t : Get r (0 : N B).v (1 : N B).v) (n : N B) :
    Bin Z hw r (rank r n) (pow n) := by
  have z : ¬ Get r (1 : N B).v (1 : N B).v := fun g => IU823FO.ir (1 : N B) (u.record g).2
  have d := bin_loop (M:=B) r ((atPair Z hw _ _ _).mpr t) (mt (atPair Z hw _ _ _).mp z)
    (fun a i => (atPair Z hw _ _ _).trans ((unit_double Z hw u a i).trans
      (atPair Z hw _ _ _).symm)) n
  exact ⟨(atPair Z hw _ _ _).mp d.1,mt (atPair Z hw _ _ _).mpr d.2⟩

theorem Bin.unique (u : UnitCut r w) {a b j : N B} (j0 : 0 < j)
    (h : Bin Z hw r a j) (t : Bin Z hw r b j) : a = b := by
  have le {m n : N B} (p : Bin Z hw r m j) (q : Bin Z hw r n j) : m ≤ n :=
    (IU823FO.total m n).resolve_right fun l =>
      q.2 (unit_le Z hw u j0 (times_le j (IU823FO.Sle.mpr l)) p.1)
  exact IU823FO.anti (le h t) (le t h)

#print axioms rank_bin
end IU892Transfer
