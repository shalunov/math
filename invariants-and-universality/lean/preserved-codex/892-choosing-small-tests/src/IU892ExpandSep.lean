import IU892RankPrefix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 870000
noncomputable section
namespace IU892Transfer
open IU.SmallTests
open IU823FO (N S V FnV graphOf bit)
open IU821FO (pow pow_pos)
universe u
variable {X : Type u} [L.Structure X] {w r s c d k H f x y a b : X}
variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw

theorem expand_sep (u : UnitCut r w) (v : UnitCut s w)
    (t : Get r (0 : N B).v (1 : N B).v) (g : Get s (0 : N B).v (1 : N B).v)
    (diff : ∃ i j, Get s i j ∧ ¬ Get r i j) :
    expand (M:=B) r ≠ expand (M:=B) s := by
  intro eq
  obtain ⟨p,q,sg,bad⟩ := diff
  obtain ⟨i,j,h,l⟩ := v.2.2 _ _ sg
  obtain ⟨pw,qw,pp⟩ := (v.record sg).1
  obtain ⟨iw,jw,_⟩ := (v.record h).1
  let P : N B := ⟨p,pw⟩
  let Q : N B := ⟨q,qw⟩
  let I : N B := ⟨i,iw⟩
  let J : N B := ⟨j,jw⟩
  let n := times Q J
  have low := (rank_bin Z hw u t n).1
  have high := (rank_bin Z hw v g n).2
  have e : rank r n = rank s n :=
    rank_agree (M:=B) (r:=r) (s:=s) (i:=n) (fun l _ => congrArg (fun v => bit v l) eq)
  have high' : ¬ Get s (S (rank r n)).v (pow n).v := fun l =>
    high ((congrArg (fun k : N B => Get s (S k).v (pow n).v) e).mp l)
  apply narrow (p:=P) (q:=Q) (i:=I) (j:=J) (d:=pow n) ((rat_cmp Z hw P Q I J).mp l) (pow_above n) (a:=rank r n)
  · exact (IU823FO.total _ _).resolve_right fun m =>
      bad (unit_le Z hw u (i:=P) (m:=rank r n) (n:=pow n) (as_pos Z hw (n:=Q) pp) (.inr m) low)
  exact (IU823FO.split_lt _ _).resolve_right fun m => high' (unit_le Z hw v (i:=S (rank r n)) (m:=I) (n:=J) (pow_pos n) m h)

#print axioms expand_sep
end IU892Transfer
