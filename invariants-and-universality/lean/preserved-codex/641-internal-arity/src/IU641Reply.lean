import IU641Comeager
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def jump (M : Model.{u}) (R : M.obj) (k w m : N M) :=
  put (put w m) (val M R (cp k m))

def Opens (M : Model.{u}) (R : M.obj) (k w t : N M) :=
  ∃ m, lo (jump M R k w m) ≤ lo t ∧ ∀ i, lo w ≤ i → i < lo (jump M R k w m) →
    look t i = look (jump M R k w m) i

def Follows (M : Model.{u}) (R x : M.obj) (k w m : N M) :=
  ∀ i, lo w ≤ i → i < lo (jump M R k w m) →
    (M.mem i.v x ↔ look (jump M R k w m) i ≠ 0)

theorem opens_dense (M : Model.{u}) (R : M.obj) (k w t : N M) :
    ∃ u, Pre t u ∧ Opens M R k w u := by
  let v := jump M R k w t
  have h : lo t ≤ lo (put w t) := by
    rw [size_put,stop]
    split
    next => exact refl _
    next e => exact ll ((total _ _).elim id (fun g => (e g).elim)) (le_of_lt (next _))
  have e : lo t < lo v := llt h (grow _ _)
  have a : lo (put t v) = lo v := by rw [size_put,stop,ite_eq_left e]
  refine ⟨put t v,prePut _ _,t,.inl a.symm,?_⟩
  intro i hw hi
  rw [look_put (w:=t) (t:=v) (a.symm ▸ (show i < lo v from hi))]
  split
  next l =>
    have b := tll l h
    have q := look_put (w:=w) (t:=t) b
    rw [ite_eq_right (nlt hw)] at q
    exact q.symm.trans ((prePut _ _).2 _ b)
  next => rfl

theorem reply_code (M : Model.{u}) (R : M.obj) :
    ∃ r, M.mem r (cantor M) ∧ DenseCode M r ∧
      ∀ x, Through M r x → ∀ k w, ∃ m, Follows M R x k w m := by
  let pred' (z : M.obj) := Opens M R (lo (lo (asN M z))) (hi (lo (asN M z))) (hi (asN M z))
  obtain ⟨r,h⟩ := sep M.omega (p:=pred') (by unfold pred' Opens jump; fw)
  have e (k t : N M) : M.mem (cp k t).v r ↔ Opens M R (lo k) (hi k) t := by
    rw [h,and_iff_right (N.ok _)]
    unfold pred'
    rw [asN_v,lo_cp,hi_cp]
  refine ⟨_,(M.power_spec _ _).mpr (fun z u => ((h _).mp u).1),?_,?_⟩
  · intro k w
    obtain ⟨t,b,a⟩ := opens_dense M R (lo k) (hi k) w
    exact ⟨t,b,(e _ _).mpr a⟩
  intro x u k w
  obtain ⟨t,l,v⟩ := u (cp k w)
  rw [e,lo_cp,hi_cp] at l
  obtain ⟨m,b,f⟩ := l
  exact ⟨m,fun i g j => by rw [v _ (tll j b),f i g j]⟩

def reply (M : Model.{u}) (R x : M.obj) (k w : N M) :=
  pick 0 (IsFirst (Follows M R x k w))

theorem replyN (R x : M.obj) {k w : Γ → N M} (hk : Num A k) (hw : Num A w) :
    Num A (fun a => reply M R x (k a) (w a)) := by
  unfold reply
  apply Num.pick
  unfold IsFirst Follows jump
  fw

theorem reply_graph (M : Model.{u}) (R : M.obj) :
    ∃ r, M.mem r (cantor M) ∧ DenseCode M r ∧
      ∀ x, Through M r x → ∃ d, ∀ k w, Follows M R x k w (val M d (cp k w)) := by
  obtain ⟨r,a,b,c⟩ := reply_code M R
  refine ⟨r,a,b,?_⟩
  intro x h
  obtain ⟨d,e⟩ := graph_exists (t:=fun i => reply M R x (lo i) (hi i))
    (by apply replyN <;> fd)
  refine ⟨d,?_⟩
  intro k w
  rw [e.val_eq,lo_cp,hi_cp]
  obtain ⟨m,l⟩ := first_exists (p:=Follows M R x k w) (by unfold Follows jump; fw) (c x h k w)
  unfold reply
  rw [pick_spec l (fun _ t => first_unique t l)]
  exact l.1

/-- Generate a play and its running word using only graphs on the
model's naturals. H maps a history key and a free move to a new history. -/
theorem dynamics (M : Model.{u}) (R H d : M.obj) (first : N M) :
    ∃ h w m : M.obj, val M h 0 = 0 ∧ val M w 0 = first ∧
      (∀ n, val M m n = val M d (cp (cp n (val M h n)) (val M w n))) ∧
      (∀ n, val M h (S n) = val M H (cp (cp n (val M h n)) (val M m n))) ∧
      ∀ n, val M w (S n) = jump M R (cp n (val M h n)) (val M w n) (val M m n) := by
  let step (n z : N M) :=
    let k := cp n (lo z)
    let a := val M d (cp k (hi z))
    cp (val M H (cp k a)) (jump M R k (hi z) a)
  have st : Step step := by
    intro Δ C i j hi hj
    unfold step jump
    dsimp only
    fw
  obtain ⟨P,g⟩ := graph_exists (t:=iter (cp 0 first) step)
    (Num.iter (s:=fun _ => step) (Num.const _) (Num.norm (V.root M)) (by apply st <;> fo))
  obtain ⟨h,eh⟩ := graph_exists (t:=fun n => lo (val M P n)) (by fd)
  obtain ⟨w,ew⟩ := graph_exists (t:=fun n => hi (val M P n)) (by fd)
  obtain ⟨m,em⟩ := graph_exists (t:=fun n => val M d (cp (cp n (val M h n)) (val M w n))) (by fd)
  refine ⟨h,w,m,?_,?_,em.val_eq,?_,?_⟩
  · rw [eh.val_eq,g.val_eq,iter_zero _ st,lo_cp]
  · rw [ew.val_eq,g.val_eq,iter_zero _ st,hi_cp]
  · intro n
    simp only [em.val_eq,eh.val_eq,ew.val_eq,g.val_eq,iter_succ _ st n]
    exact lo_cp _ _
  · intro n
    simp only [em.val_eq,eh.val_eq,ew.val_eq,g.val_eq,iter_succ _ st n]
    exact hi_cp _ _

end IU641.FO
