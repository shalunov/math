import SharpActualEMInnerChange
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {J : V.obj → Prop} {A β γ b x y j U O C E S : V.obj}

private def three (V : ZFCModel.{0}) (x y j : V.obj) (k : Fin 3) :=
  if k.val = 0 then x else if k.val = 1 then y else j

private theorem threeLater {z : V.obj} (ord : ∀ r, J r → V.Ordinal r)
    (jx : J x) (jy : J y) (jj : J j) (zx : ¬ V.mem x z) (oz : V.Ordinal z)
    (xy : V.mem x y) (yj : V.mem y j) : later V J z (three V x y j) := by
  have xj := (ord _ jj).1 _ yj _ xy
  constructor
  · intro k
    unfold three
    split
    · exact ⟨jx,zx⟩
    split
    · exact ⟨jy,fun yz => zx (oz.1 _ yz _ xy)⟩
    · exact ⟨jj,fun jz => zx (oz.1 _ jz _ xj)⟩
  · intro k l kl
    unfold three
    split <;> split <;> first | omega | split
    all_goals first | assumption | omega | split
    all_goals first | assumption | omega

/-- Only three moving variables are needed, even if the assignment
contains a nonstandard number of earlier names. -/
theorem sharp_actual_em_tail_change_bounded (ag : V.sub A b)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) β)
    (jx : J x) (jy : J y) (jj : J j) (bx : V.mem b x) (xy : V.mem x y) (yj : V.mem y j)
    (f : sharpEMCutFrame V A j U O C E S) : sharpEMChange V A b x y U C S := by
  have ord := fun r h => (tail.ord r h).1
  have ox := ord _ jx
  have ob := ord_mem ox bx
  obtain ⟨φ,read⟩ := sharp_actual_em_tail_change_formula ob ag tail
  obtain ⟨p,q,r,W,Q,D,F,T,jp,jq,jr,xp,bp,pq,qr,g,yes⟩ :=
    sharp_actual_em_change_collision ord tail.blocks ob ag ox
  have left := threeLater ord jx jy jj (IU16410.not_self V _) ox xy yj
  have px : ¬ V.mem p x := fun h => IU16410.not_self V _ (ox.1 _ h _ xp)
  have right := threeLater ord jp jq jr px ox pq qr
  have var : ∀ n, varies V x (fun z => z = A) (three V x y j) (three V p q r)
      (sharpEMChangeEnv V A b x y j n) (sharpEMChangeEnv V A b p q r n) := by
    intro n
    rcases n with _|_|_|_|n
    · exact .inl ⟨rfl,.inr bx⟩
    · exact .inr ⟨⟨0,by decide⟩,rfl,rfl⟩
    · exact .inr ⟨⟨1,by decide⟩,rfl,rfl⟩
    · exact .inr ⟨⟨2,by decide⟩,rfl,rfl⟩
    · exact .inl ⟨rfl,.inl rfl⟩
  exact (read _ _ _ _ _ _ _ _ _ f ag bx xy yj).mp
    ((tail.good _ jx 3 _ _ left right _ _ var φ).mpr
      ((read _ _ _ _ _ _ _ _ _ g ag bp pq qr).mpr yes))

/-- Move every lower ordinal at once through the same actual change.
The finite bounding level depends only on the root and assignment,
never on a choice of a new class of points. -/
theorem sharp_actual_em_tail_change (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) β)
    (jx : J x) (jy : J y) (jj : J j) (gx : V.mem γ x) (xy : V.mem x y) (yj : V.mem y j)
    (f : sharpEMCutFrame V A j U O C E S) : sharpEMChange V A x x y U C S := by
  intro a d am dm vary c cc
  obtain ⟨n,nw,read⟩ := sharp_actual_em_internal_prefix f.2 cc
  obtain ⟨b,bx,gb,bound⟩ := sharp_actual_em_change_bound (tail.ord _ jx).1
    (sharp_actual_em_inner_limits tail jx) gx am nw
  have ab : V.sub A b := fun _ h => gb _ (ag _ h)
  have ch := sharp_actual_em_tail_change_bounded ab tail jx jy jj bx xy yj f
  have lu := sharp_actual_em_order_last f.1.2
  have uc := sharp_marked_stage_is_member f.1.1 lu
  have au := (sharp_actual_em_history_mark ab f.1.1
    (f.1.1.1 _ yj _ ((tail.ord _ jy).1.1 _ xy _ bx)) lu).2.1
  obtain ⟨r,_,rm,rt,_,ra⟩ := sharp_actual_em_inner_truncate uc au nw am
  obtain ⟨s,_,sm,st,_,sd⟩ := sharp_actual_em_inner_truncate uc au nw dm
  refine (read r a rm am ra).symm.trans (Iff.trans (ch r s rm sm ?_ c cc) (read s d sm dm sd))
  intro h hw
  by_cases hn : V.mem h n
  · rw [ra _ hn,sd _ hn]
    rcases vary h hw with ⟨eq,ax⟩|mv
    · exact .inl ⟨eq,ax.imp_right (bound _ hn)⟩
    · exact .inr mv
  exact .inl ⟨(rt _ hw hn).trans (st _ hw hn).symm,.inl (rt _ hw hn)⟩
end IU13B2.Dyadic.InternalTree.Loom
