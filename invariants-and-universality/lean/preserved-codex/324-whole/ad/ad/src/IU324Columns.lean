import IU324Closure
import CECanonical321
import IU311Rows
open IU16410 IU823FO Classical
open CE321 hiding space above
open IU322.Internal (hat space injection mem_hat mem_space roster_small roster_large)
noncomputable section
namespace IU324AD
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c x y z g F G J : M.obj} {f h : Γ → M.obj}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

variable {n w e l t r i j L d : M.obj} {k : N M} {X : Form M}

theorem thin_ad (ad : AD M) (ht : injection M t (space M) (space M)) :
    ∃ e l g, Thinning M t e l g := thin (IU311Internal.printed_canonical_3_1_1 M ad) ht

theorem hat_iff (x : M.obj) : M.mem x (hat M) ↔ Listed M x :=
  (mem_hat M x).trans ((roster_small M x).symm.trans (Bridge.listed x))

theorem space_iff (x : M.obj) : M.mem x (space M) ↔ Listed M x ∧ Endless M x := by
  rw [mem_space,← roster_large]
  refine ⟨Bridge.output,?_⟩
  rintro ⟨hx,f,rng,inj⟩
  obtain ⟨p,hp,eq⟩ := IU311Internal.map_exists M.omega ((V.const f).rd (V.root M))
  refine ⟨(Bridge.listed _).mpr hx,p,hp,fun u v hu hv h => ?_,fun u hu => ?_⟩
  · rw [eq u hu,eq v hv] at h
    exact congrArg N.v (inj ⟨u,hu⟩ ⟨v,hv⟩ h)
  · rw [eq u hu]
    exact rng ⟨u,hu⟩

theorem copy_graph (p : Copy M e) :
    ∃ E, injection M E (hat M) (space M) ∧ ∀ x, M.mem x (hat M) → read M E x = read M e x := by
  obtain ⟨E,hE,k⟩ := IU311Internal.map_exists (hat M) ((V.const e).rd (V.root M))
  refine ⟨E,⟨hE,fun x hx => ?_,fun x y hx hy eq => ?_⟩,k⟩
  · rw [k _ hx,space_iff]
    exact p.maps _ ((hat_iff _).mp hx)
  · rw [k _ hx,k _ hy] at eq
    exact p.injective _ _ ((hat_iff _).mp hx) ((hat_iff _).mp hy) eq

/-- Ordered inputs denote unordered sets by their model image. -/
def Size (M : Model.{u}) (n a : M.obj) :=
  ∃ f, IU311Internal.On M n f ∧ Distinct M n f ∧ push M f n = a
def Domain (M : Model.{u}) (n a : M.obj) := M.sub a (space M) ∧ Size M n a

theorem size_finite {m : N M} (h : Size M m.v a) : Small M a := by
  obtain ⟨f,_,_,rfl⟩ := h
  exact (nsmall m).image ((V.const f).rd (V.root M))

theorem dpush (p : V A f) (q : V A h) : V A (fun t => push M (f t) (h t)) :=
  dimg q (p.up.rd (V.last _))

theorem size_range (n w : M.obj) (d : Distinct M n w) : Size M n (push M w n) := by
  obtain ⟨k,hk,ev⟩ := IU311Internal.map_exists n ((V.const w).rd (V.root M))
  refine ⟨k,hk,fun x y hx hy eq => d x y hx hy ?_,M.ext _ _ fun y => ?_⟩
  · rwa [← ev x hx,← ev y hy]
  · rw [push_iff,push_iff]
    exact exists_congr fun x => and_congr_right fun hx => by rw [ev _ hx]

theorem lift_read (e w : M.obj) (h : M.mem i n) :
    read M (liftTuple M e n w) i = read M e (read M w i) :=
  read_graph (p:=fun x => read M e (read M w x)) (by ob) h

theorem lift_domain (p : Copy M e) (h : Tuple M n w) (d : Distinct M n w) :
    Domain M n (push M (liftTuple M e n w) n) := by
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (push_iff _ _ _).mp hx
    rw [lift_read _ _ hi,space_iff]
    exact p.maps _ (h.2 _ hi)
  · apply size_range
    intro i j hi hj eq
    rw [lift_read _ _ hi,lift_read _ _ hj] at eq
    exact d _ _ hi hj (p.injective _ _ (h.2 _ hi) (h.2 _ hj) eq)

theorem col_mem (hw : Presents X w) (hz : M.sub z M.omega) :
    M.mem (col M X.n.v w z) X.car :=
  hw.2 ▸ (in_shape _ _).2.2.2 z hz

/-- The permanent pools use addresses strictly below k. The k-th pool
has one address per internal bit, assigned to a or b by the real r. -/
def ink (M : Model.{u}) (d L : M.obj) (k : N M) (a b r z i : M.obj) :=
  (∃ j u : N M, j < k ∧ M.mem (read M L j.v) d ∧ z = singletonReal (cp j u) ∧
    M.mem i (read M L j.v)) ∨
  (∃ u : N M, z = singletonReal (cp k u) ∧ M.mem i (if M.mem u.v r then a else b))

def pool (M : Model.{u}) (d L : M.obj) (k : N M) (a b r i : M.obj) :=
  cut M (M.power M.omega) fun z => ink M d L k a b r z i
def switch (X : Form M) (L : M.obj) (k : N M) (a b r : M.obj) :=
  graph M X.n.v (pool M X.car L k a b r)

theorem dpool (d L : M.obj) (k : N M) (a b : M.obj) (p : V A f) (q : V A h) :
    V A (fun t => pool M d L k a b (f t) (h t)) := by
  unfold pool ink
  apply dcut
  · exact V.const _
  so

theorem dswitch (X : Form M) (L : M.obj) (k : N M) (a b : M.obj) (p : V A f) :
    V A (fun t => switch X L k a b (f t)) :=
  dgraph (V.const _) (dpool _ _ _ _ _ p.up (V.last _))

theorem ink_iff (d L : M.obj) (k : N M) (a b r z i : M.obj) :
    M.mem z (pool M d L k a b r i) ↔ ink M d L k a b r z i := by
  rw [pool,mem_cut _ (by unfold ink; so)]
  refine ⟨And.right,fun h => ⟨(M.power_spec _ _).mpr ?_,h⟩⟩
  rcases h with ⟨_,_,_,_,rfl,_⟩|⟨_,rfl,_⟩ <;> exact single_real _

theorem pixel (X : Form M) (L : M.obj) (k : N M) (a b r z : M.obj) (hi : M.mem i X.n.v) :
    M.mem z (read M (switch X L k a b r) i) ↔ ink M X.car L k a b r z i := by
  rw [switch,read_graph (dpool _ _ _ _ _ (V.const r) (V.root M)) hi,ink_iff]

theorem switch_tuple (X : Form M) (L : M.obj) (k : N M) (a b r : M.obj) :
    Tuple M X.n.v (switch X L k a b r) := by
  refine ⟨graph_canon _ (dpool _ _ _ _ _ (V.const r) (V.root M)),fun i hi => ?_⟩
  let s := read M (switch X L k a b r) i
  let p := fun u => if M.mem (singletonReal (asN M u)) s
    then singletonReal (asN M u) else M.pair M.omega M.omega
  have e : V (base M) p := by unfold p; so
  have is (z) (h : M.mem z s) : ∃ j : N M, z = singletonReal j := by
    rcases (pixel X L k a b r z hi).mp h with ⟨_,_,_,_,h',_⟩|⟨_,h',_⟩ <;> exact ⟨_,h'⟩
  have sub : M.sub s (M.power M.omega) := by
    intro z hz
    obtain ⟨j,rfl⟩ := is z hz
    exact (M.power_spec _ _).mpr (single_real _)
  refine ⟨sub,graph M M.omega p,fun z => ⟨fun hz => ⟨(M.power_spec _ _).mp (sub z hz),?_⟩,?_⟩⟩
  · obtain ⟨j,rfl⟩ := is z hz
    refine ⟨j,?_⟩
    rw [read_graph e j.ok]
    change M.mem (singletonReal j) s at hz
    simp only [p,asN_v,ite_eq_left hz]
  · rintro ⟨hr,j,rfl⟩
    rw [read_graph e j.ok] at hr ⊢
    unfold p at hr ⊢
    split
    · assumption
    next h => rw [ite_eq_right h] at hr; exact (real_blank M hr).elim

theorem fixed_ink (d L : M.obj) {j : N M} (hj : j < k) (hd : M.mem (read M L j.v) d)
    (a b r : M.obj) (u : N M) (i : M.obj) :
    ink M d L k a b r (singletonReal (cp j u)) i ↔ M.mem i (read M L j.v) := by
  constructor
  · rintro (⟨m,v,_,_,h,hv⟩|⟨v,h,_⟩)
    · obtain ⟨rfl,_⟩ := cp_inj (single_inj h)
      exact hv
    · exact (ne_of_lt hj (cp_inj (single_inj h)).1).elim
  · exact fun h => .inl ⟨j,u,hj,hd,rfl,h⟩

theorem moving_col (X : Form M) (L : M.obj) (k : N M) (ha : M.mem a X.car)
    (hb : M.mem b X.car) (r : M.obj) (u : N M) :
    col M X.n.v (switch X L k a b r) (singletonReal (cp k u)) =
      if M.mem u.v r then a else b := by
  have sb : M.sub (if M.mem u.v r then a else b) X.n.v :=
    (M.power_spec _ _).mp (X.bounds _ (by split <;> assumption))
  apply M.ext
  intro i
  rw [mem_col]
  constructor
  · rintro ⟨hi,hi'⟩
    rcases (pixel X L k a b r _ hi).mp hi' with ⟨j,_,hj,_,h,_⟩|⟨_,h,hi''⟩
    · exact (ne_of_lt hj (cp_inj (single_inj h)).1.symm).elim
    · obtain ⟨_,rfl⟩ := cp_inj (single_inj h)
      exact hi''
  · exact fun h => ⟨sb i h,(pixel X L k a b r _ (sb i h)).mpr (.inr ⟨u,rfl,h⟩)⟩

def Covers (X : Form M) (L : M.obj) (k : N M) :=
  ∀ y, M.mem y X.car → ∃ j : N M, j < k ∧ read M L j.v = y

theorem fixed_pixel (h : Covers X L k) (hy : M.mem y X.car) :
    ∃ z, M.sub z M.omega ∧ ∀ a b r i, M.mem i X.n.v →
      (M.mem z (read M (switch X L k a b r) i) ↔ M.mem i y) := by
  obtain ⟨j,hj,rfl⟩ := h _ hy
  exact ⟨_,single_real (cp j 0),fun a b r _ hi =>
    (pixel X L k a b r _ hi).trans (fixed_ink _ _ hj hy _ _ _ _ _)⟩

theorem switch_shape (h : Covers X L k) (ha : M.mem a X.car) (hb : M.mem b X.car)
    (r : M.obj) : Presents X (switch X L k a b r) := by
  refine ⟨switch_tuple _ _ _ _ _ _,subeq ?_ ?_⟩
  · intro x hx
    apply ((mem_shape _ _ _).mp hx).2
    refine ⟨X.bot,X.top,fun _ _ => X.inf,fun z _ => ?_⟩
    by_cases u : ∃ j : N M, z = singletonReal (cp k j)
    · obtain ⟨j,rfl⟩ := u
      rw [moving_col X L k ha hb]
      split <;> assumption
    by_cases v : ∃ j m : N M, j < k ∧ M.mem (read M L j.v) X.car ∧ z = singletonReal (cp j m)
    · obtain ⟨j,m,hj,hd,rfl⟩ := v
      suffices col M X.n.v (switch X L k a b r) (singletonReal (cp j m)) = read M L j.v by
        rwa [this]
      apply M.ext
      intro i
      rw [mem_col]
      have sub := (M.power_spec _ _).mp (X.bounds _ hd)
      exact ⟨fun e => (fixed_ink _ _ hj hd _ _ _ _ _).mp
        ((pixel X L k a b r _ e.1).mp e.2),fun e => ⟨sub _ e,(pixel X L k a b r _ (sub _ e)).mpr
        ((fixed_ink _ _ hj hd _ _ _ _ _).mpr e)⟩⟩
    suffices col M X.n.v (switch X L k a b r) z = M.empty by rw [this]; exact X.bot
    apply M.ext
    intro i
    rw [mem_col]
    refine iff_of_false ?_ (M.empty_spec _)
    rintro ⟨hi,hz⟩
    rcases (pixel X L k a b r z hi).mp hz with ⟨j,m,hj,hd,eq,_⟩|⟨m,eq,_⟩
    · exact v ⟨j,m,hj,hd,eq⟩
    · exact u ⟨m,eq⟩
  · intro y hy
    obtain ⟨z,hz,p⟩ := fixed_pixel h hy
    have eq : col M X.n.v (switch X L k a b r) z = y := by
      apply M.ext
      intro i
      rw [mem_col]
      have sb := (M.power_spec _ _).mp (X.bounds _ hy)
      exact ⟨fun e => (p _ _ _ _ e.1).mp e.2,fun e => ⟨sb _ e,(p _ _ _ _ (sb _ e)).mpr e⟩⟩
    exact eq ▸ (in_shape _ _).2.2.2 z hz

end IU324AD
