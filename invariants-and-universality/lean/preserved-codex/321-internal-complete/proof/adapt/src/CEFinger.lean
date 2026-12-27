import CEAxis
open IU16410 IU823FO Classical
noncomputable section
namespace CE321.Bridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

variable {D w v e r : M.obj} {n : N M}

def relabel (M : Model.{u}) (D r t : M.obj) :=
  graph M D fun x => read M t (read M r x)
def mask (M : Model.{u}) (n D c t : M.obj) :=
  cut M (M.power (prod M D n)) fun r =>
    (∀ x, M.mem x D → M.mem (read M r x) n) ∧ read M c (relabel M D r t) = M.one
theorem relabel_at (r w : M.obj) (h : M.mem x D) :
    read M (relabel M D r w) x = read M w (read M r x) := read_graph (by pf) h
theorem vmask (p : V A f) (q : V A g) (r : V A h) (s : V A k) :
    V A (fun x => mask M (f x) (g x) (h x) (k x)) := by unfold mask relabel; pf
theorem mask_mem (n D c w r : M.obj) : M.mem r (mask M n D c w) ↔
    M.mem r (M.power (prod M D n)) ∧ (∀ x, M.mem x D → M.mem (read M r x) n) ∧
      read M c (relabel M D r w) = M.one :=
  mem_cut _ (by unfold relabel; pf) _
theorem mask_bound (n D c w : M.obj) :
    M.mem (mask M n D c w) (M.power (M.power (prod M D n))) :=
  (M.power_spec _ _).mpr fun _ hr => ((mask_mem _ _ _ _ _).mp hr).1

def left (n : N M) (t : M.obj) := graph M n.v (read M t)
def right (n : N M) (t : M.obj) :=
  graph M n.v fun x => read M t (plus n (asN M x)).v

theorem halves (n : N M) (p : Tuple M n.v w) (q : Tuple M n.v v) :
    left n (cat n n w v) = w ∧ right n (cat n n w v) = v := by
  constructor
  · refine Eq.trans ?_ p.1.symm
    apply graph_congr _ (by pf) (by pf)
    exact fun _ h => cat_left _ _ _ h
  refine Eq.trans ?_ q.1.symm
  apply graph_congr _ (by pf) (by pf)
  intro x hx; obtain ⟨j,h,rfl⟩ := natMem n hx
  rw [asN_v,cat_right n w v h]

def compareMask (n : N M) (D c t : M.obj) :=
  if mask M n.v D c (left n t) = mask M n.v D c (right n t) then M.one else M.empty

theorem compare_iff (c D : M.obj) (p : Tuple M n.v w) (q : Tuple M n.v v) :
    compareMask n D c (cat n n w v) = M.one ↔ mask M n.v D c w = mask M n.v D c v := by
  rw [compareMask,(halves _ p q).1,(halves _ p q).2]
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (one_ne M).symm (by assumption)

theorem compare_ord (n : N M) (D c t : M.obj) : M.Ordinal (compareMask n D c t) := by
  unfold compareMask; split
  · exact IU311Internal.ordinal_succ (IU311Internal.empty_is_ordinal _)
  exact IU311Internal.empty_is_ordinal _

theorem vcompare {n : Γ → N M} (hn : Num A n) (p : V A f) (q : V A g) (s : V A h) :
    V A (fun x => compareMask (n x) (f x) (g x) (h x)) := by
  unfold compareMask left right
  repeat' first | pstep | with_reducible apply vmask

def result (e c D : M.obj) (n : N M) (k : N M) (t : M.obj) :=
  mask M n.v D c (liftTuple M e n.v (marked k n.v t))

theorem repeats (s : Small M D) (e c t : M.obj) (n : N M) :
    ∃ i j, i ≠ j ∧ result e c D n i t = result e c D n j t := by
  apply byContradiction; intro no
  have inj (i j) (h : result e c D n i t = result e c D n j t) : i = j :=
    byContradiction fun g => no ⟨i,j,g,h⟩
  have d : V (base M) (fun x => result e c D n (asN M x) t) := by
    unfold result liftTuple
    repeat' first | pstep | with_reducible apply vmarked | with_reducible apply vmask
  have finite := (small_iff _).mpr (s.product (nsmall n)).power.power
  obtain ⟨j,h⟩ := finite.bound _ d inj
  exact h j (refl _) (mask_bound _ _ _ _)

def Stable (e D c : M.obj) (n : N M) :=
  ∀ x y, Tuple M (plus n n).v x → Tuple M (plus n n).v y →
    Distinct M (plus n n).v x → Distinct M (plus n n).v y →
    IU311Internal.EqualShape M (plus n n).v x y →
    compareMask n D c (liftTuple M e (plus n n).v x) =
      compareMask n D c (liftTuple M e (plus n n).v y)

theorem transfer (P : Copy M e) (s : Small M D) (h : Stable e D c n)
    (p : Tuple M n.v w) (q : Tuple M n.v v) (d : Distinct M n.v w) (b : Distinct M n.v v)
    (a : shape M n.v w = shape M n.v v) {k l : N M} (z : k ≠ l) :
    result e c D n k w = result e c D n l v := by
  obtain ⟨i,j,t,u⟩ := repeats s e c w n
  have eq := h _ _ (cat_tuple (mark_tuple i p) (mark_tuple j p))
    (cat_tuple (mark_tuple k p) (mark_tuple l q))
    (cat_inj (mark_distinct i p d) (mark_distinct j p d) (mark_cross t p p))
    (cat_inj (mark_distinct k p d) (mark_distinct l q b) (mark_cross z p q))
    (axes_equal p p p q t z rfl a)
  rw [cat_lift,cat_lift] at eq
  have F {x} (r : Tuple M n.v x) (k : N M) := (lift_full P.maps _ _ (mark_tuple k r)).1
  exact (compare_iff c D (F p k) (F q l)).mp
    (eq.symm.trans ((compare_iff c D (F p i) (F p j)).mpr u))

theorem fixed_mask (P : Copy M e) (s : Small M D) (h : Stable e D c n)
    (p : Tuple M n.v w) (q : Tuple M n.v v) (d : Distinct M n.v w) (b : Distinct M n.v v)
    (a : shape M n.v w = shape M n.v v) :
    mask M n.v D c (liftTuple M (pre e 0) n.v w) = mask M n.v D c (liftTuple M (pre e 0) n.v v) := by
  rw [pre_lift _ _ p,pre_lift _ _ q]
  exact (transfer P s h p q d b a (Ne.symm (sn 0))).trans
    (transfer P s h q q b b rfl (sn 0))

end CE321.Bridge
