import RR.ModelConnections
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

theorem full_pair (n : N M) : cp (lo n) (hi n) = n := by
  have h : ∃ a b, cp a b = n := by
    apply D.ind (r:=fun i => ∃ a b, cp a b = i) _ ⟨0,0,by simp [cp]⟩ _ n
    · fd
    rintro i ⟨a,b,rfl⟩
    rcases casesN a with rfl|⟨a,rfl⟩
    · exact ⟨S b,0,by simp [cp,ts]⟩
    · exact ⟨a,S b,by simp [cp,sp]⟩
  obtain ⟨a,b,rfl⟩ := h
  rw [lo_cp,hi_cp]

def node (s i : N M) := S (cp s i)
def tail (i : N M) := hi (pred i)
def label (s i t : N M) :=
  if i = node s (tail i) then (if look t (tail i) = 0 then (1 : N M) else 0) else 0
def push (s i t : N M) := put t (tab (S i) (fun _ => label s i t))
def record (s n : N M) := iter 0 (push s) n
def flag (s i : N M) := label s i (record s i)
def hop (s i : N M) := if flag s i = 0 then node s i else tail i

variable {o : Fn M} {X Y Z : Γ → N M}

theorem pushD (hs : Num A X) (hu : Num A Y) (ht : Num A Z) :
    Num A (fun z => push (X z) (Y z) (Z z)) := by
  apply ht.put
  apply hu.s.tab
  unfold FnV label node tail
  fw

theorem recordD (hs : Num A X) (hu : Num A Y) :
    Num A (fun z => record (X z) (Y z)) := by
  apply Num.iter (s:=fun z => push (X z)) (Num.const _) hu
  apply pushD <;> fw

theorem hopD (hs : Num A X) (hu : Num A Y) :
    Num A (fun z => hop (X z) (Y z)) := by
  unfold hop flag label node tail
  repeat' first | with_reducible apply recordD | fo6

theorem labelPC (u : Computes o a) (v : Computes o b) (t : Computes o c) :
    Computes o (fun i => label (a i) (b i) (c i)) :=
  (Check.eq v (u.pair v.prev.right).succ).choose
    ((t.look v.prev.right).ifz (kon _) (kon _)) (kon _)

theorem recordPC (u : Computes o a) (v : Computes o b) :
    Computes o (fun i => record (a i) (b i)) := by
  apply loop (s:=fun i => push (a i)) v (kon _)
  apply ident.right.right.put
  apply Computes.tab (r:=fun i _ => label (a (lo i)) (lo (hi i)) (hi (hi i))) ident.right.left.succ
  exact labelPC (u.ap ident.left.left) ident.left.right.left ident.left.right.right

theorem hopPC (u : Computes o a) (v : Computes o b) :
    Computes o (fun i => hop (a i) (b i)) :=
  (labelPC u v (recordPC u v)).ifz (u.pair v).succ v.prev.right

theorem pushStep (s : N M) : Step (push s) := fun i t => pushD (Num.const s) i t
theorem record_next (s n : N M) : record s (S n) = push s n (record s n) :=
  iter_succ _ (pushStep s) _

theorem record_len (s n : N M) : lo (record s n) = n := by
  apply D.ind (r:=fun n => lo (record s n) = n) _ _ _ n
  · apply Num.eq ((recordD (Num.const s) (Num.norm (V.root M))).lo) (Num.norm (V.root M))
  · rw [record,iter_zero _ (pushStep s),lo_zero]
  intro i h
  rw [record_next,push,size_put,stop,lo_tab,h,ite_eq_left (next _)]

theorem record_at (s : N M) (h : i < n) : look (record s n) i = flag s i := by
  apply D.ind (r:=fun n => i < n → look (record s n) i = flag s i) _
    (fun e => (lt0 _ e).elim) _ n h
  · repeat' first | with_reducible apply recordD | fo6
  intro j ih e
  have t : i < lo (record s (S j)) := by rwa [record_len]
  rw [record_next,push] at t ⊢
  rw [look_put t,record_len]
  rcases ltS.mp e with rfl|u
  · rw [ite_eq_right (fun h => ne_of_lt h rfl),look_tab (inside_const _) e]
    rfl
  rw [ite_eq_left u,ih u]

@[simp] theorem tail_node (s i : N M) : tail (node s i) = i := by
  rw [tail,node,pred_s,hi_cp]

theorem grows (s i : N M) : i < node s i := ltS.mpr (cpR _ _)

theorem flag_node (s i : N M) : flag s (node s i) = if flag s i = 0 then 1 else 0 := by
  unfold flag label
  rw [tail_node,ite_eq_left rfl,record_at s (grows s i)]
  rfl

theorem down (h : flag s i ≠ 0) : i = node s (tail i) := by
  apply Classical.byContradiction; intro t
  exact h (ite_eq_right t)

theorem twice (s i : N M) : hop s (hop s i) = i := by
  by_cases e : flag s i = 0
  · rw [hop.eq_def s i,ite_eq_left e,hop,flag_node,ite_eq_left e,ite_eq_right nz,tail_node]
  have h := down e
  have q : flag s (tail i) = 0 := by
    apply Classical.byContradiction; intro t
    exact e ((congrArg (flag s) h).trans (by rw [flag_node,ite_eq_right t]))
  rw [hop.eq_def s i,ite_eq_right e,hop,ite_eq_left q,← h]

theorem rises (h : s ≠ lo (pred i)) : i < hop s i := by
  have e : flag s i = 0 := by
    apply Classical.byContradiction; intro t
    have p := congrArg (fun z => lo (pred z)) (down t)
    simp only [node,pred_s,lo_cp] at p
    exact h p.symm
  rw [hop.eq_def s i,ite_eq_left e]
  exact grows _ _

end Shift
end Lottery
end Listing
end RR.Internal
