import IU324Values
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

variable {n w v e l t i S₀ S₁ T u : M.obj} {m k r : N M}

def inputs (M : Model.{u}) (n : M.obj) := cut M (M.power (space M)) (Size M n)

theorem inputs_iff (n x : M.obj) : M.mem x (inputs M n) ↔ Domain M n x := by
  rw [inputs,mem_cut _ (dsize (V.const _) (V.root M)),M.power_spec]
  rfl

def Coloring (M : Model.{u}) (n c : M.obj) :=
  IU311Internal.On M (inputs M n) c ∧ Bounded M n (space M) c M.omega

theorem countable_iff (n c : M.obj) :
    CountableToOne M n c ↔ Bounded M n (space M) c M.omega := by
  constructor
  · intro h y
    obtain ⟨f,t,d⟩ := h y
    have ok (x) (hx : M.mem x (fiberSet M n (space M) c y)) :
        Domain M n x ∧ read M c x = y := by
      obtain ⟨s,u,k⟩ := (fiber_iff _ _ _ _ _).mp hx
      exact ⟨⟨s,u⟩,k⟩
    exact mkEmb ((V.const f).rd (V.root M)) (fun x hx => t _ (ok x hx).1 (ok x hx).2)
      (fun a b ha hb => d _ _ (ok a ha).1 (ok b hb).1 (ok a ha).2 (ok b hb).2)
  · intro h y
    obtain ⟨f,_,t,d⟩ := h y
    have mem (x) (hx : Domain M n x) (eq : read M c x = y) :=
      (fiber_iff _ _ _ _ _).mpr ⟨hx.1,hx.2,eq⟩
    exact ⟨f,fun x hx e => t _ (mem x hx e),
      fun x z hx hz ex ez => d _ _ (mem x hx ex) (mem z hz ez)⟩

def witness (M : Model.{u}) (n : M.obj) := graph M (inputs M n) (cl M)
theorem witness_read (h : Domain M n a) : read M (witness M n) a = cl M a :=
  read_graph (dcl (V.root M)) ((inputs_iff _ _).mpr h)

theorem witness_fiber (sub : M.sub S₀ (space M)) (n y : M.obj) :
    fiberSet M n S₀ (witness M n) y = fiberSet M n S₀ (fixed M) y := by
  apply M.ext
  intro a
  rw [fiber_iff,fiber_iff]
  refine and_congr_right fun s => and_congr_right fun h => ?_
  rw [witness_read ⟨subtrans s sub,h⟩,fixed_read (subtrans s sub)]

theorem witness_bounded (sub : M.sub S₀ (space M)) {b : M.obj} :
    Bounded M n S₀ (witness M n) b ↔ Bounded M n S₀ (fixed M) b :=
  forall_congr' fun y => by rw [witness_fiber sub]

theorem witness_coloring (pos : (0 : N M) < m) : Coloring M m.v (witness M m.v) :=
  ⟨Bridge.on_graph _ (dcl (V.root M)),(witness_bounded (subrefl _)).mpr
    ((countable_iff _ _).mp (fixed_countable pos))⟩

theorem onto_copy (ht : injection M t (space M) (space M)) (sa : M.sub a (space M)) :
    M.sub (push M t a) (space M) := subtrans (push_sub _ sa) (copy_sub ht)

def restrictColor (M : Model.{u}) (t c : M.obj) :=
  graph M (M.power (space M)) fun a => read M c (push M t a)
def restrictedFamily (M : Model.{u}) (T t F : M.obj) :=
  graph M T fun i => restrictColor M t (read M F i)

theorem restrict_read (t c : M.obj) (sa : M.sub a (space M)) :
    read M (restrictColor M t c) a = read M c (push M t a) :=
  read_graph ((V.const c).rd (dpush (V.const t) (V.root M))) ((M.power_spec _ _).mpr sa)

theorem restrictedFamily_read (t F : M.obj) (hi : M.mem i T) :
    read M (restrictedFamily M T t F) i = restrictColor M t (read M F i) :=
  read_graph (p:=fun x => restrictColor M t (read M F x)) (by unfold restrictColor push; qo) hi

theorem pull_countable (ht : injection M t (space M) (space M)) (h : CountableToOne M n c) :
    CountableToOne M n (restrictColor M t c) := by
  intro y
  obtain ⟨f,r,d⟩ := h y
  have dom (a) (ha : Domain M n a) : Domain M n (push M t a) :=
    ⟨onto_copy ht ha.1,map_size ha.2 (fun _ _ hx hy => ht.2.2 _ _ (ha.1 _ hx) (ha.1 _ hy))⟩
  obtain ⟨g,_,ev⟩ := IU311Internal.map_exists (inputs M n)
    ((V.const f).rd (dpush (V.const t) (V.root M)))
  refine ⟨g,fun a ha ea => ?_,fun a b ha hb ea eb eq => ?_⟩
  · rw [ev _ ((inputs_iff _ _).mpr ha)]
    exact r _ (dom _ ha) ((restrict_read _ _ ha.1).symm.trans ea)
  · rw [ev _ ((inputs_iff _ _).mpr ha),ev _ ((inputs_iff _ _).mpr hb)] at eq
    exact push_cancel ht.2.2 ha.1 hb.1 (d _ _ (dom _ ha) (dom _ hb)
      ((restrict_read _ _ ha.1).symm.trans ea) ((restrict_read _ _ hb.1).symm.trans eb) eq)

theorem push_bound (ht : injection M t (space M) (space M)) (s : M.sub S₀ (space M))
    (h : Bounded M n S₀ (restrictColor M t c) r.v) :
    Bounded M n (push M t S₀) c r.v := by
  intro y
  obtain ⟨f,_,k⟩ := back (show Distinct M (space M) t from ht.2.2)
  have rep (x) (hx : M.mem x (fiberSet M n (push M t S₀) c y)) :
      M.mem (push M f x) (fiberSet M n S₀ (restrictColor M t c) y) ∧ push M t (push M f x) = x := by
    obtain ⟨sx,sz,e⟩ := (fiber_iff _ _ _ _ _).mp hx
    have di : Distinct M S₀ t := fun _ _ hu hv => ht.2.2 _ _ (s _ hu) (s _ hv)
    obtain ⟨a,sa,ha,rfl⟩ := on_image di sx sz
    have inv : push M f (push M t a) = a := by
      apply M.ext
      intro z
      rw [push_iff]
      constructor
      · rintro ⟨w,hw,rfl⟩
        obtain ⟨u,hu,rfl⟩ := (push_iff _ _ _).mp hw
        rwa [k _ (s _ (sa _ hu))]
      · exact fun hz => ⟨_,pushed t hz,(k _ (s _ (sa _ hz))).symm⟩
    rw [inv]
    exact ⟨(fiber_iff _ _ _ _ _).mpr ⟨sa,ha,(restrict_read _ _ (subtrans sa s)).trans e⟩,rfl⟩
  exact Emb.comp (mkEmb (dpush (V.const f) (V.root M)) (fun _ hx => (rep _ hx).1)
    (fun _ _ hx hz eq => (rep _ hx).2.symm.trans ((congrArg _ eq).trans (rep _ hz).2))) (h y)

theorem further (ht : injection M t (space M) (space M)) (he : injection M e (hat M) (space M)) :
    ∃ f, injection M f (space M) (space M) ∧
      (∀ x, M.mem x (space M) → read M f x = read M t (read M e x)) ∧
      M.sub (push M f (space M)) (push M t (push M e (hat M))) := by
  obtain ⟨f,hf,ev⟩ := IU311Internal.map_exists (space M)
    ((V.const t).rd ((V.const e).rd (V.root M)))
  have rng (x) (hx : M.mem x (space M)) := he.2.1 x (space_hat hx)
  refine ⟨f,⟨hf,fun x hx => ?_,fun x y hx hy eq => ?_⟩,ev,fun y hy => ?_⟩
  · rw [ev _ hx]; exact ht.2.1 _ (rng x hx)
  · rw [ev _ hx,ev _ hy] at eq
    exact he.2.2 _ _ (space_hat hx) (space_hat hy) (ht.2.2 _ _ (rng x hx) (rng y hy) eq)
  · obtain ⟨x,hx,rfl⟩ := (push_iff _ _ _).mp hy
    rw [ev _ hx]
    exact pushed t (pushed e (space_hat hx))

theorem prescribed_upper (ad : AD M) {ord : M.obj} (wo : Well M T ord) (cnt : Family M T u F)
    (ht : injection M t (space M) (space M)) :
    ∃ e f, injection M e (hat M) (space M) ∧ injection M f (space M) (space M) ∧
      (∀ x, M.mem x (space M) → read M f x = read M t (read M e x)) ∧
      M.sub (push M f (space M)) (push M t (space M)) ∧
      ∀ i, M.mem i T → 0 < ar M u i → ∀ r, Maximum M (ar M u i) r →
        Bounded M (ar M u i).v (push M f (space M)) (read M F i) r.v := by
  have cnt' : Family M T u (restrictedFamily M T t F) := by
    intro i hi
    rw [restrictedFamily_read _ _ hi]
    exact pull_countable ht (cnt i hi)
  obtain ⟨e,he,_,upper⟩ := simultaneous_bound ad wo cnt'
  obtain ⟨f,hf,ev,sb⟩ := further ht he
  have se : M.sub (push M e (hat M)) (space M) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (push_iff _ _ _).mp hy
    exact he.2.1 _ hx
  refine ⟨e,f,he,hf,ev,subtrans sb (push_sub _ se),fun i hi pos r R => ?_⟩
  have h := upper i hi pos r ((maximum_iff _ _).mp R)
  rw [restrictedFamily_read _ _ hi] at h
  exact restricted (push_bound ht se h) sb

end IU324AD
