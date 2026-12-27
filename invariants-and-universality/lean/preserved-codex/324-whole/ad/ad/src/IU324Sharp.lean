import IU324Venn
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

variable {j n w v e l t i S₀ : M.obj} {m k r b₀ : N M}

def fixed (M : Model.{u}) := graph M (M.power (space M)) (cl M)

theorem fixed_read (h : M.sub a (space M)) : read M (fixed M) a = cl M a :=
  read_graph (dcl (V.root M)) ((M.power_spec _ _).mpr h)

theorem fixed_graph (M : Model.{u}) : IU311Internal.On M (M.power (space M)) (fixed M) :=
  Bridge.on_graph _ (dcl (V.root M))

theorem fixed_bound (pos : (0 : N M) < m) (R : Formula M m r) :
    Bounded M m.v (space M) (fixed M) r.v := by
  intro y
  apply count_bound pos R
  · exact fun _ h => ((fiber_iff _ _ _ _ _).mp h).2.1
  intro a b ha hb
  obtain ⟨sa,_,ea⟩ := (fiber_iff _ _ _ _ _).mp ha
  obtain ⟨sb,_,eb⟩ := (fiber_iff _ _ _ _ _).mp hb
  exact (fixed_read sa).symm.trans ((ea.trans eb.symm).trans (fixed_read sb))

theorem fixed_countable (pos : (0 : N M) < m) : CountableToOne M m.v (fixed M) := by
  obtain ⟨r,R⟩ := formula_exists pos
  intro y
  obtain ⟨f,_,rng,di⟩ := fixed_bound pos R y
  have mem (x) (hx : Domain M m.v x) (eq : read M (fixed M) x = y) :=
    (fiber_iff _ _ _ _ _).mpr ⟨hx.1,hx.2,eq⟩
  exact ⟨f,fun x hx e => IU311Internal.bounded_nat r _ (rng _ (mem x hx e)),
    fun x z hx hz ex ez => di _ _ (mem x hx ex) (mem z hz ez)⟩

theorem copy_sub (ht : injection M t (space M) (space M)) :
    M.sub (push M t (space M)) (space M) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (push_iff _ _ _).mp hy
  exact ht.2.1 x hx

theorem decoded_choice (h : Venn M j w) (s : M.sub S₀ (space M))
    (members : ∀ x, M.mem x (parts M j) → M.mem (decode M w x) S₀)
    (ha : M.mem a (choices M n j)) :
    M.mem (img M a (decode M w)) (fiberSet M n S₀ (fixed M) (cl M (push M w j))) := by
  have d := ddecode w (V.root M)
  obtain ⟨sa,all,sz⟩ := (choice_iff _ _ _).mp ha
  have sub : M.sub (img M a (decode M w)) S₀ := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (mem_img _ d _).mp hy
    exact members x (sa _ hx)
  have inc : M.sub (push M w j) (img M a (decode M w)) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := (push_iff _ _ _).mp hy
    exact (mem_img _ d _).mpr ⟨_,all i hi,by rw [decode,push_single,meet_one]⟩
  have sb : M.sub (img M a (decode M w)) (cl M (push M w j)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (mem_img _ d _).mp hy
    obtain ⟨t,p⟩ := (parts_iff _ _).mp (sa x hx)
    exact (indexed_iff _ _ _).mpr ⟨x,t,p,rfl⟩
  refine (fiber_iff _ _ _ _ _).mpr ⟨sub,number_image sz d
    (fun x y hx hy => h.inj (sa x hx) (sa y hy)),?_⟩
  rw [fixed_read (subtrans sub s)]
  exact subeq (subtrans (cl_mono sb) (by rw [idempotent]; exact subrefl _)) (cl_mono inc)

theorem all_choices (h : Venn M j w) (s : M.sub S₀ (space M))
    (members : ∀ x, M.mem x (parts M j) → M.mem (decode M w x) S₀) (n : M.obj) :
    Emb M (choices M n j) (fiberSet M n S₀ (fixed M) (cl M (push M w j))) :=
  mkEmb (v:=fun a => img M a (decode M w)) (dimg (V.root M) (ddecode w (V.last _)))
    (fun _ h' => decoded_choice h s members h')
    (fun _ _ ha hb => image_cancel (ddecode w (V.root M)) (fun _ _ => h.inj)
      ((choice_iff _ _ _).mp ha).1 ((choice_iff _ _ _).mp hb).1)

/-- The same two graphs, with the same original injection, work for
every internal j and n. All subfamilies are model objects. -/
def Realized (M : Model.{u}) (t g : M.obj) :=
  ∀ j : N M, ∃ w, Tuple M j.v w ∧ Venn M j.v w ∧
    Venn M j.v (liftTuple M g j.v w) ∧
    (∀ a, M.mem a (parts M j.v) →
      decode M (liftTuple M g j.v w) a = read M g (decode M w a) ∧
      M.mem (decode M (liftTuple M g j.v w) a) (push M t (space M))) ∧
    basis M (cl M (push M (liftTuple M g j.v w) j.v)) = push M (liftTuple M g j.v w) j.v ∧
    ∀ n : N M, Emb M (choices M n.v j.v)
      (fiberSet M n.v (push M t (space M)) (fixed M) (cl M (push M (liftTuple M g j.v w) j.v)))

theorem prescribed (ad : AD M) (ht : injection M t (space M) (space M)) :
    ∃ e l g, Thinning M t e l g ∧ Realized M t g := by
  obtain ⟨e,l,g,H⟩ := thin_ad ad ht
  refine ⟨e,l,g,H,fun j => ?_⟩
  obtain ⟨w,hw,h⟩ := pools j
  have p := H.full hw h
  exact ⟨w,hw,h,p,fun _ => H.all_meets hw,p.indispensable,fun _ =>
    all_choices p (copy_sub ht) (fun _ h' => (H.all_meets hw h').2) _⟩

theorem sharp (ad : AD M) (ht : injection M t (space M) (space M)) (R : Formula M m r) :
    ∃ y, Size M r.v (fiberSet M m.v (push M t (space M)) (fixed M) y) := by
  obtain ⟨_,_,g,_,real⟩ := prescribed ad ht
  obtain ⟨j,pj,lj,s⟩ := R.2
  obtain ⟨w,_,_,_,_,_,att⟩ := real j
  let y := cl M (push M (liftTuple M g j.v w) j.v)
  let a := fiberSet M m.v (push M t (space M)) (fixed M) y
  have lo : Emb M r.v a := (Size.into s).comp (att m)
  have hi : Emb M a r.v := by
    apply Emb.comp _ (fixed_bound (tll pj lj) R y)
    apply inclusion
    intro x hx
    obtain ⟨q,b,h⟩ := (fiber_iff _ _ _ _ _).mp hx
    exact (fiber_iff _ _ _ _ _).mpr ⟨subtrans q (copy_sub ht),b,h⟩
  have fin : Small M a := by
    have sy : Small M y := cl_finite ((nsmall j).image
      ((V.const (liftTuple M g j.v w)).rd (V.root M)))
    apply sy.power.down
    intro x hx
    obtain ⟨q,_,h⟩ := (fiber_iff _ _ _ _ _).mp hx
    rw [fixed_read (subtrans q (copy_sub ht))] at h
    exact (M.power_spec _ _).mpr (h ▸ sub_cl x)
  obtain ⟨k,sz⟩ := numbered fin
  have eq := anti (emb_le (lo.comp sz.rev.into)) (emb_le (sz.into.comp hi))
  exact ⟨y,eq.symm ▸ sz⟩

theorem push_id (a : M.obj) : ∃ t, injection M t a a ∧ push M t a = a := by
  obtain ⟨t,ht,d,e⟩ := size_id a
  exact ⟨t,⟨ht,fun _ h => e ▸ pushed t h,d⟩,e⟩

theorem restricted (h : Bounded M n a c r.v) (s : M.sub b a) : Bounded M n b c r.v := by
  intro y
  apply Emb.comp _ (h y)
  apply inclusion
  intro x hx
  obtain ⟨q,u,v⟩ := (fiber_iff _ _ _ _ _).mp hx
  exact (fiber_iff _ _ _ _ _).mpr ⟨subtrans q s,u,v⟩

theorem sharp_iff (ad : AD M) (ht : injection M t (space M) (space M)) (R : Formula M m r)
    (b : N M) : Bounded M m.v (push M t (space M)) (fixed M) b.v ↔ r ≤ b := by
  constructor
  · intro h
    obtain ⟨y,s⟩ := sharp ad ht R
    exact emb_le (s.into.comp (h y))
  · intro h y
    obtain ⟨j,pj,lj,_⟩ := R.2
    exact (restricted (fixed_bound (tll pj lj) R) (copy_sub ht) y).comp (inclusion (num_sub h))

end IU324AD
