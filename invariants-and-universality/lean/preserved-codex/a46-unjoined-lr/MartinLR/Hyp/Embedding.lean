import MartinLR.Hyp.Transport
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

variable {o K : Real M} {T : N M → Prop}

def EndAt (o : Real M) (w i : N M) :=
  Desc o w ∧ ∃ n, lo w = S n ∧ look w n = i

def Node (o : Real M) (a i : N M) := ∃ w, addr w = a ∧ EndAt o w i

theorem nodeD (o : Real M) : RelD M (Node o) := by
  intro Γ A I J a i
  apply D.exN
  let w := Num.norm (V.last A)
  apply D.and (w.s.s.s.eq a.up); apply D.and (descD (RV.const _) w)
  apply D.exN
  let n := Num.norm (V.last A.up)
  exact (w.up.lo.eq n.s).and ((w.up.look n).eq i.up.up)

theorem EndAt.dom (e : EndAt o w i) : Dom o i := by
  obtain ⟨d,n,h,rfl⟩ := e
  exact (d n (by rw [h];exact next _)).1

theorem EndAt.more (a : EndAt o w i) (h : Well o) (p : Lt o j i) :
    EndAt o (extend w j) j := by
  obtain ⟨d,n,u,rfl⟩ := a
  refine ⟨fun k t => ?_,lo w,ext_len _ _,ext_last _ _⟩
  rw [ext_len,ltS] at t
  rcases t with rfl|t
  · rw [ext_last,ext_len]
    exact ⟨(h.1.1 _ _ p).1,fun l => (ir _ l).elim⟩
  rw [← (ext_pre w j).2 k t]
  refine ⟨(d k t).1,fun _ => ?_⟩
  rcases Sle.mpr t with q|q
  · rw [q,ext_last]
    rwa [injS (q.trans u)]
  rw [← (ext_pre w j).2 _ q]
  exact (d k t).2 q

def firstNode (i : N M) := addr (extend (cp 0 0) i)
def move (k : N M) := addr (extend (decode (lo k)) (hi k))

theorem first_node (a : Dom o i) : Node o (firstNode i) i := by
  let w := cp (0:N M) 0
  refine ⟨extend w i,rfl,fun j t => ?_,lo w,ext_len _ _,ext_last _ _⟩
  rw [ext_len,ltS] at t
  have z : lo w = 0 := lo_cp _ _
  rw [anti t (by rw [z];exact zle _),ext_last,ext_len]
  exact ⟨a,fun l => (ir _ l).elim⟩

open Computes in
theorem movePC (s : Fn M) : Computes s move :=
  (ident.left.prev.prev.prev.left.succ.pair
    (ident.right.pair ident.left.prev.prev.prev.right)).succ.succ.succ

open Computes in
theorem firstNodePC (s : Fn M) : Computes s firstNode :=
  ((kon _).pair (ident.pair (kon _))).succ.succ.succ

theorem layer_second (T : N M → Prop) : layer T (S 1) = S 1 := by
  have a : addr (decode (S (1 : N M))) ≠ S 1 := fun e => sn _ (injS (injS e))
  simp [layer,sn,a]

theorem upper (d : LocalPred M T) (a : T w) : Lt (bound T) (addr w) 1 := by
  apply (rel_lt (P:=Before T) (@beforeD _ T d) _ _).mpr
  left
  rw [layer_tree a,layer_first]
  exact next _

theorem upper_two (d : LocalPred M T) : Lt (bound T) 1 (S 1) := by
  apply (rel_lt (P:=Before T) (@beforeD _ T d) _ _).mpr
  right
  rw [layer_first,layer_second,block,ite_eq_right (Ne.symm (ne_of_lt (next _)))]
  exact ⟨rfl,next _⟩

theorem embedding (a : Well o) (b : TLe o x) (d : LocalPred M T) (wf : NoPath T)
    (sub : ∀ w, Desc o w → T w) :
    TLe (hierarchy o x) (join x (lower (bound T) (columns (bound T) x) 1)) := by
  have h := bound_full (T:=T) d wf
  apply transport (R:=Node o) a h.1 (TLe.refl _) b (nodeD _) (movePC _) (firstNodePC _)
    _ _ (fun _ t => first_node t)
  · intro i u n
    obtain ⟨w,e,p⟩ := first_node u
    rw [← e]
    apply same_bit
    rw [lower_iff,lo_cp]
    exact and_iff_right (upper (T:=T) d (sub _ p.1))
  · rintro _ _ ⟨w,rfl,p⟩
    exact ⟨h.2.1 _,p.dom⟩
  rintro _ i j ⟨w,rfl,p⟩ l
  have t := p.more a l
  rw [move,lo_cp,hi_cp,decode_addr]
  exact ⟨earlier (T:=T) d (sub _ p.1) (sub _ t.1),_,rfl,t⟩

open Computes in
theorem row_le (h : Well K) (a : Dom K i) (x : Real M) :
    TLe (question K x (columns K x) i) (hierarchy K x) := by
  apply (Computes.ap (join_r x (columns K x)) ((kon i).pair ident)).cong
  exact correct h x i a

open Computes in
theorem row_pre (h : Well K) (a : Lt K i j) (x : Real M) :
    TLe (question K x (columns K x) i) (join x (lower K (columns K x) j)) := by
  apply (Computes.ap (join_r x (lower K (columns K x) j)) ((kon i).pair ident)).cong
  intro n
  apply same_bit
  rw [lower_iff,lo_cp,correct h x i (h.1.1 _ _ a).1]
  exact and_iff_right a

theorem two_more (d : LocalPred M T) (wf : NoPath T)
    (p : TLe b (join x (lower (bound T) (columns (bound T) x) 1))) :
    TLe (jump (jump b)) (hierarchy (bound T) x) := by
  have h := bound_full (T:=T) d wf
  have j := upper_two (T:=T) d
  exact (jump_mono ((jump_mono p).trans (row_pre h.1 j x))).trans (row_le h.1 (h.2.1 _) x)

end MartinLR.Hyp
