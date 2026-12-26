import IU622Correspondence
open IU16410 IU823FO Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622F
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

/-- Least element of a definable nonempty subclass of the internal omega.
The fallback is never used for a live requirement. -/
def least (P : N M → Prop) := pick 0 (fun n => P n ∧ ∀ t, t < n → ¬ P t)

theorem least_spec {P : N M → Prop} (d : D (base M) (fun a => P (asN M a)))
    (h : ∃ i, P i) : P (least P) ∧ ∀ t, t < least P → ¬ P t := by
  obtain ⟨s,hs⟩ := sep M.omega d
  have e : ∀ i : N M, M.mem i.v s ↔ P i := by
    intro i; rw [hs,asN_v,and_iff_right i.ok]
  obtain ⟨i,hi⟩ := h
  obtain ⟨x,hx,m⟩ := M.foundation s (fun eq => M.empty_spec _ (eq ▸ (e i).mpr hi))
  let n : N M := ⟨x,((hs x).mp hx).1⟩
  have p := (e n).mp hx
  have q : ∀ t, t < n → ¬P t := fun t ht k => m t.v ht ((e _).mpr k)
  have k : least P = n := by
    apply pick_spec ⟨p,q⟩
    rintro z ⟨hz,b⟩
    rcases total z n with (a|a)|a
    · exact a
    · exact (q z a hz).elim
    · exact (b n a p).elim
  rw [k]
  exact ⟨p,q⟩

theorem numLeast {p : Γ → N M → Prop}
    (d : D A.up (fun a => p a.1 (asN M a.2))) :
    Num A (fun a => least (p a)) := by
  apply Num.pick (r:=fun a i => p a i ∧ ∀ t, t < i → ¬p a t)
  apply D.and d
  apply D.allN
  apply D.imp
  · fo
  apply D.neg
  apply D.pull (B:=A.up.up) (r:=fun a => (a.1.1,a.2)) d
  intro t h
  rcases h with rfl|⟨v,hv,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,.inr ⟨v,hv,rfl⟩,rfl⟩

theorem cp_mono {a b c d : N M} (h : a ≤ c) (q : b ≤ d) : cp a b ≤ cp c d :=
  ll (monoL _ (monoT (ll (monoL _ h) (monoR _ q)))) (monoR _ q)

def cap (n b : N M) := stack (fun _ => b) n
def roof (n b : N M) := cp n (cap n b)
theorem cap_num (x : Num A i) (y : Num A j) :
    Num A (fun v => cap (i v) (j v)) := by unfold cap stack; fx

theorem cap_s (n b : N M) : cap (S n) b = cp b (cap n b) :=
  stack_s (graph_exists (t:=fun _ => b) (Num.const _)) _

theorem cap_mono {m n : N M} (b : N M) (h : m ≤ n) : cap m b ≤ cap n b := by
  apply D.ind (r:=fun k => m ≤ k → cap m b ≤ cap k b) _ _ _ n h
  · unfold cap stack; fx
  · intro u; rw [anti u (zle _)]; exact refl _
  intro k ih p
  rcases p with p|p
  · rw [p]; exact refl _
  · rw [cap_s]; exact ll (ih (ltS.mp p)) (cpR _ _)

theorem tab_bound {t : Fn M} (ht : Inside t) {m n b : N M} (mn : m ≤ n)
    (h : ∀ i, i < m → t i ≤ b) : tab m t ≤ roof n b := by
  apply cp_mono mn
  apply ll _ (cap_mono b mn)
  apply D.ind (r:=fun k => (∀ i, i < k → t i ≤ b) → stack t k ≤ cap k b) _ _ _ m h
  · obtain ⟨_,rfl⟩ := ht.repr
    unfold cap stack; fx
  · intro _
    unfold cap stack
    rw [iter_zero _ (s:=fun i w => cp (t i) w) (by
          intro Γ A i j di dj; exact ((FnV.fixed ht).call di).cp dj),
        iter_zero _ (s:=fun _ w => cp b w) (by intro Γ A i j _ dj; exact (Num.const _).cp dj)]
    exact refl _
  · intro k ih q
    rw [stack_s ht,cap_s]
    exact cp_mono (q _ (next _)) (ih (fun i hi => q i (ltS.mpr (.inr hi))))

/-- An open test for arity m+1 is a family of basic boxes. Its code W
is an actual set of the model. A word entry is read through bool. -/
def Cell (W : M.obj) (m j w : N M) : Prop := M.atPair W (cp m j).v w.v

def Dense (W : M.obj) : Prop :=
  ∀ m j v : N M, ∃ w, Cell W m j w ∧
    ∀ i, i < S m → Pre (look v i) (look w i)

def Extends (b T U : N M) := ∀ z, z < b → Pre (look T z) (look U z)
def Occupied (b m p : N M) :=
  (∀ i, i < S m → look p i < b) ∧
  ∀ i k, i < S m → k < S m → look p i = look p k → i = k
def Pass (W : M.obj) (m j p T : N M) :=
  ∃ w, Cell W m j w ∧ ∀ i, i < S m → Pre (look w i) (look T (look p i))

def Task (W : M.obj) (b s T : N M) :=
  Occupied b (lo s) (hi (hi s)) → Pass W (lo s) (lo (hi s)) (hi (hi s)) T

theorem extends_refl (b T : N M) : Extends b T T := fun _ _ => Pre.refl _
theorem extends_trans {b T U R : N M} (p : Extends b T U) (q : Extends b U R) :
    Extends b T R := fun z h => (p z h).trans (q z h)

theorem task_mono {W : M.obj} {b s T U : N M} (h : Task W b s T) (p : Extends b T U) :
    Task W b s U := by
  intro o
  obtain ⟨w,v,t⟩ := h o
  exact ⟨w,v,fun i hi => (t _ hi).trans (p _ (o.1 _ hi))⟩

def edit (T p m w z : N M) :=
  if ∃ i, i < S m ∧ look p i = z then
    look w (pick 0 (fun i => i < S m ∧ look p i = z))
  else look T z

theorem edit_inside (T p m w : N M) : Inside (edit T p m w) := by
  apply graph_exists
  unfold edit
  apply Num.cond
  · fw
  · apply Num.look
    · fw
    apply Num.pick (r:=fun x i => i < S m ∧ look p i = asN M x)
    fw
  · fw

theorem edit_at {b m p : N M} (o : Occupied b m p) (T w : N M) {i : N M} (hi : i < S m) :
    edit T p m w (look p i) = look w i := by
  unfold edit
  rw [ite_eq_left (show ∃ j, j < S m ∧ look p j = look p i from ⟨i,hi,rfl⟩)]
  exact congrArg (look w) (pick_spec ⟨hi,rfl⟩ (fun z e => o.2 z i e.1 hi e.2))

theorem meet_one {W : M.obj} (dense : Dense W) (b s T : N M) :
    ∃ U, Extends b T U ∧ Task W b s U := by
  let m := lo s
  let p := hi (hi s)
  let j := lo (hi s)
  by_cases o : Occupied b m p
  · let v := fun i => look T (look p i)
    have h : Inside v := graph_exists (t:=v) (by unfold v; fw)
    obtain ⟨w,hw,bigger⟩ := dense m j (tab (S m) v)
    let U := tab b (edit T p m w)
    have eq : ∀ i, i < S m → look U (look p i) = look w i := by
      intro i hi
      exact (look_tab (edit_inside _ _ _ _) (o.1 _ hi)).trans (edit_at o _ _ hi)
    refine ⟨U,?_,fun _ => ⟨w,hw,fun i hi => (eq i hi).symm ▸ Pre.refl (look w i)⟩⟩
    intro z hz
    by_cases live : ∃ i, i < S m ∧ look p i = z
    · obtain ⟨i,hi,rfl⟩ := live
      rw [eq _ hi]
      have t := bigger i hi
      rw [look_tab h hi] at t
      exact t
    · unfold U
      rw [look_tab (edit_inside _ _ _ _) hz,edit,ite_eq_right live]
      exact Pre.refl _
  · exact ⟨T,extends_refl _ _,fun a => (o a).elim⟩

def Good (W : M.obj) (b T n U : N M) :=
  Extends b T U ∧ ∀ s, s < n → Task W b s U

theorem dGood (h : V A f) (hb : Num A i) (ht : Num A j) (hn : Num A k) (hu : Num A l) :
    D A (fun a => Good (f a) (i a) (j a) (k a) (l a)) := by
  unfold Good Extends Task Occupied Pass Cell Sets.atPair
  fpure

theorem meet_all {W : M.obj} (dense : Dense W) (b T n : N M) :
    ∃ U, Good W b T n U := by
  apply D.ind (r:=fun k => ∃ U, Good W b T k U) _ _ _ n
  · apply D.exN
    apply dGood <;> fo
  · exact ⟨T,extends_refl _ _,fun _ h => (lt0 _ h).elim⟩
  · rintro k ⟨R,p,h⟩
    obtain ⟨U,q,v⟩ := meet_one dense b k R
    refine ⟨U,extends_trans p q,?_⟩
    intro s hs
    rcases ltS.mp hs with rfl|e
    · exact v
    · exact task_mono (h s e) q

/-- All arities m+1 with m ≤ n, all j ≤ n, all distinct assignments
of their positions to the level's nodes. -/
def cutoff (n b : N M) := S (cp n (cp n (roof (S n) b)))
def refineLevel (W : M.obj) (n b T : N M) :=
  least (Good W b T (cutoff n b))

theorem numRefine (h : V A f) (hn : Num A i) (hb : Num A j) (ht : Num A k) :
    Num A (fun a => refineLevel (f a) (i a) (j a) (k a)) := by
  unfold refineLevel
  apply numLeast
  unfold cutoff roof cap stack
  apply dGood <;> fx

theorem refined {W : M.obj} (d : Dense W) (n b T : N M) :
    Good W b T (cutoff n b) (refineLevel W n b T) :=
  (least_spec (P:=Good W b T (cutoff n b)) (by apply dGood <;> fo)
    (meet_all d b T _)).1

theorem registered {W : M.obj} (d : Dense W) {m j n b T : N M}
    (mn : m ≤ n) (jn : j ≤ n) {p : Fn M} (hp : Inside p)
    (small : ∀ i, i < S m → p i < b)
    (inj : ∀ i k, i < S m → k < S m → p i = p k → i = k) :
    ∃ w, Cell W m j w ∧ ∀ i, i < S m → Pre (look w i) (look (refineLevel W n b T) (p i)) := by
  let t := tab (S m) p
  have l : t ≤ roof (S n) b := tab_bound hp (monoS mn) (fun i e => .inr (small i e))
  have a := (refined d n b T).2 (cp m (cp j t)) (ltS.mpr (cp_mono mn (cp_mono jn l)))
  unfold Task at a
  simp only [lo_cp,hi_cp] at a
  have q : ∀ i, i < S m → look t i = p i := fun _ e => look_tab hp e
  have h : Occupied b m t := by
    constructor
    · intro i hi; rw [q _ hi]; exact small _ hi
    · intro i k hi hk e; rw [q _ hi,q _ hk] at e; exact inj _ _ hi hk e
  obtain ⟨w,v,k⟩ := a h
  exact ⟨w,v,fun i e => by rw [← q i e]; exact k i e⟩

end IU622F
