import IU823Join
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}
variable {o a b c : Fn M}

-- A word pairs its length with a stack of entries, most recent first.
def stack (f : Fn M) (n : N M) := iter 0 (fun i w => cp (f i) w) n
def tab (n : N M) (f : Fn M) := cp n (stack f n)
def pop (w n : N M) := iter w (fun _ x => hi x) n
def look (w i : N M) := lo (pop (hi w) (cut (pred (lo w)) i))
def stop (w t : N M) := if lo w < lo t then lo t else S (lo w)
def put (w t : N M) := tab (stop w t) (fun j => if j < lo w then look w j else look t j)

theorem pop_shift (w n : N M) : pop w (S n) = pop (hi w) n := by
  have t : Step (M:=M) (fun _ x => hi x) := fun _ h => h.hi
  apply D.ind (r:=fun k => pop w (S k) = pop (hi w) k) _ _ _ n
  · unfold pop; fx
  · unfold pop; rw [iter_succ _ t,iter_zero _ t,iter_zero _ t]
  · intro i h; unfold pop at *; rw [iter_succ _ t,iter_succ (hi w) t,h]

theorem stack_s (h : Inside a) (n : N M) : stack a (S n) = cp (a n) (stack a n) :=
  iter_succ _ (by intro Γ A i j d k; exact ((FnV.fixed h).call d).cp k) _

@[simp] theorem lo_tab (n : N M) (a : Fn M) : lo (tab n a) = n := lo_cp _ _
theorem look_tab (h : Inside a) {n i : N M} (e : i < n) : look (tab n a) i = a i := by
  apply D.ind (r:=fun k => i < k → look (tab k a) i = a i) _ (fun z => (lt0 _ z).elim) _ n e
  · obtain ⟨f,rfl⟩ := h.repr
    unfold look tab pop stack; fx
  intro k ih hk
  unfold look tab
  rw [lo_cp,hi_cp,stack_s h,pred_s]
  rcases ltS.mp hk with rfl|u
  · rw [(cut_le _ _).mpr (refl _),pop,
      iter_zero _ (s:=fun _ x => hi x) (fun _ h => h.hi),lo_cp]
  · rw [cutstep u,pop_shift,hi_cp]
    have p := ih u
    unfold look tab at p
    rwa [lo_cp,hi_cp] at p

theorem Num.tab {r : Γ → Fn M} (d : Num A i) (e : FnV A r) :
    Num A (fun a => IU823FO.tab (i a) (r a)) := by
  obtain ⟨u,k,rfl⟩ := e.repr
  unfold IU823FO.tab stack; fx
theorem Num.look (d : Num A i) (e : Num A j) :
    Num A (fun a => IU823FO.look (i a) (j a)) := by unfold IU823FO.look pop; fx
theorem Num.put (d : Num A i) (e : Num A j) :
    Num A (fun a => IU823FO.put (i a) (j a)) := by
  unfold IU823FO.put stop
  apply Num.tab; · fx
  unfold FnV; repeat' first | with_reducible apply Num.look | fo4

syntax "fo6" : tactic
macro_rules
  | `(tactic| fo6) => `(tactic| first
    | with_reducible apply Num.put | with_reducible apply Num.look
    | fo5)
macro "fw" : tactic => `(tactic| repeat' fo6)

theorem Computes.tab {r : N M → Fn M} (d : Computes o a)
    (e : Computes o (fun i => r (lo i) (hi i))) :
    Computes o (fun i => IU823FO.tab (a i) (r i)) := by
  apply d.pair
  have p : Computes o (fun i => r (lo i) (lo (hi i))) :=
    (e.ap (ident.left.pair ident.right.left)).cong (by intro i; simp only [lo_cp,hi_cp])
  exact loop (s:=fun i j w => cp (r i j) w) d (kon _) (p.pair ident.right.right)

theorem Computes.look (d : Computes o a) (e : Computes o b) :
    Computes o (fun i => IU823FO.look (a i) (b i)) :=
  (loop (s:=fun _ _ w => hi w) (d.left.prev.cut e) d.right ident.right.right.right).left
theorem Computes.put (d : Computes o a) (e : Computes o b) :
    Computes o (fun i => IU823FO.put (a i) (b i)) := by
  apply Computes.tab (d.left.iflt e.left e.left d.left.succ)
  have u := d.ap ident.left
  have v := e.ap ident.left
  exact ident.right.iflt u.left (u.look ident.right) (v.look ident.right)

@[simp] theorem size_put (w t : N M) : lo (put w t) = stop w t := lo_tab _ _
theorem grow (w t : N M) : lo w < lo (put w t) := by
  rw [size_put,stop]; split
  · assumption
  · exact next _
theorem look_put {w t i : N M} (h : i < lo (put w t)) :
    look (put w t) i = if i < lo w then look w i else look t i := by
  rw [size_put] at h
  exact look_tab (a:=fun j => if j < lo w then look w j else look t j)
    (graph_exists (by fw)) h

def Pre (w t : N M) := lo w ≤ lo t ∧ ∀ i, i < lo w → look w i = look t i
theorem Pre.refl (w : N M) : Pre w w := ⟨IU823FO.refl _,fun _ _ => rfl⟩
theorem Pre.trans {u v w : N M} (h : Pre u v) (k : Pre v w) : Pre u w :=
  ⟨ll h.1 k.1,fun i hi => (h.2 i hi).trans (k.2 i (tll hi h.1))⟩
theorem prePut (w t : N M) : Pre w (put w t) := by
  refine ⟨.inr (grow _ _),fun i hi => ?_⟩
  rw [look_put (trans hi (grow _ _)),ite_eq_left hi]

theorem D.pre (d : Num A i) (e : Num A j) :
    D A (fun a => Pre (i a) (j a)) := by unfold Pre; fw

theorem put_pad {u v : N M} (h : Pre u v) (w t : N M) :
    put (put u (put v w)) t = put (put v w) t := by
  have lt := llt h.1 (grow v w)
  have e : lo (put u (put v w)) = lo (put v w) := by
    rw [size_put,stop,ite_eq_left lt]
  let a := put u (put v w)
  let b := put v w
  have eq : lo a = lo b := e
  have v' (i) (hi : i < lo a) : look a i = look b i := by
    rw [look_put (w:=u) (t:=b) hi]
    split
    next p => exact (h.trans (prePut v w)).2 i p
    next => rfl
  change put a t = put b t
  unfold put stop
  rw [eq]
  apply congrArg (tab _)
  funext i
  split
  next r => exact v' i (eq.symm ▸ r)
  next => rfl

theorem lo_zero : lo (0 : N M) = 0 := by
  have e : cp (0 : N M) 0 = 0 := by simp [cp]
  simpa only [e] using lo_cp (M:=M) 0 0
end IU823FO
