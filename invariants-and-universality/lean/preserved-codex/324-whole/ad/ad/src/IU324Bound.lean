import IU324Binomial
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

variable {j n w v y' u T E P i : M.obj} {m k l r : N M}

def mark (M : Model.{u}) (j w x : M.obj) :=
  cut M j fun i => M.sub x (read M w i) ∧ (M.mem x (push M w j) → x = read M w i)

theorem dmark (j w : M.obj) (t : V A f) : V A (fun z => mark M j w (f z)) := by
  unfold mark push
  ob

theorem mark_iff (j w x i : M.obj) : M.mem i (mark M j w x) ↔
    M.mem i j ∧ M.sub x (read M w i) ∧ (M.mem x (push M w j) → x = read M w i) := by
  rw [mark,mem_cut _ (by ob)]

theorem mark_single (di : Distinct M j w) (hi : M.mem i j) :
    mark M j w (read M w i) = M.singleton i := by
  apply M.ext
  intro y
  rw [mark_iff,single]
  exact ⟨fun h => di _ _ h.1 hi (h.2.2 (pushed w hi)).symm,
    by rintro rfl; exact ⟨hi,subrefl _,fun _ => rfl⟩⟩

theorem push_single (g x : M.obj) : push M g (M.singleton x) = M.singleton (read M g x) := by
  apply M.ext
  intro y
  rw [push_iff,single]
  exact ⟨fun ⟨i,hi,e⟩ => e.trans (congrArg _ ((single _ _).mp hi)),
    fun e => ⟨_,(single x x).mpr rfl,e⟩⟩

def decode (M : Model.{u}) (w d : M.obj) := meet M (push M w d)

theorem ddecode (w : M.obj) (t : V A f) : V A (fun z => decode M w (f z)) :=
  dmeet (dpush (V.const _) t)

theorem mark_correct (di : Distinct M j w) (h : M.mem x (cl M (push M w j))) :
    M.mem (mark M j w x) (parts M j) ∧ decode M w (mark M j w x) = x := by
  by_cases u : M.mem x (push M w j)
  · obtain ⟨i,hi,rfl⟩ := (push_iff _ _ _).mp u
    rw [mark_single di hi,decode,push_single,meet_one]
    exact ⟨singles_sub _ _ ((singles_iff _ _).mpr ⟨i,hi,rfl⟩),rfl⟩
  obtain ⟨m,e⟩ := factor h
  have z : push M w (mark M j w x) = above M (push M w j) x := by
    apply M.ext
    intro y
    rw [push_iff,above_iff,push_iff]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have t := (mark_iff _ _ _ _).mp hi
      exact ⟨⟨i,t.1,rfl⟩,t.2.1⟩
    · rintro ⟨⟨i,hi,rfl⟩,t⟩
      exact ⟨_,(mark_iff _ _ _ _).mpr ⟨hi,t,fun he => (u he).elim⟩,rfl⟩
  rw [decode,z]
  exact ⟨(parts_iff _ _).mpr ⟨fun _ h' => ((mark_iff _ _ _ _).mp h').1,
    (pos_push _ _).mp (by rw [z]; exact ((parts_iff _ _).mp m).2)⟩,e.symm⟩

theorem image_cancel {v : M.obj → M.obj} (d : V (base M) v)
    (i : ∀ x y, M.mem x c → M.mem y c → v x = v y → x = y)
    (ha : M.sub a c) (hb : M.sub b c) (e : img M a v = img M b v) : a = b := by
  have one (a b) (s : M.sub a c) (t : M.sub b c) (eq : img M a v = img M b v) : M.sub a b := by
    intro x hx
    have h := (mem_img a d _).mpr ⟨x,hx,rfl⟩
    rw [eq] at h
    obtain ⟨y,hy,k⟩ := (mem_img _ d _).mp h
    exact (i x y (s _ hx) (t _ hy) k).symm ▸ hy
  exact subeq (one _ _ ha hb e) (one _ _ hb ha e.symm)

theorem push_cancel (i : Distinct M c g) (ha : M.sub a c) (hb : M.sub b c)
    (e : push M g a = push M g b) : a = b :=
  image_cancel ((V.const g).rd (V.root M)) i ha hb e

/-- The choice map is defined on all generating families in this fiber.
Indispensable rows use singletons even when one contains another. -/
theorem encode (di : Distinct M j w) (sub : M.sub a (cl M (push M w j)))
    (inc : M.sub (push M w j) a) (s : Size M n a) :
    M.mem (img M a (mark M j w)) (choices M n j) := by
  have h := dmark j w (V.root M)
  refine (choice_iff _ _ _).mpr ⟨?_,?_,number_image s h ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (mem_img _ h _).mp hy
    exact (mark_correct di (sub _ hx)).1
  · exact fun i hi => (mem_img _ h _).mpr ⟨_,inc _ (pushed w hi),(mark_single di hi).symm⟩
  · intro x y hx hy eq
    exact (mark_correct di (sub _ hx)).2.symm.trans
      ((congrArg _ eq).trans (mark_correct di (sub _ hy)).2)

theorem count_bound (pos : (0 : N M) < m) (R : Formula M m r)
    (s : ∀ a, M.mem a F → Size M m.v a)
    (const : ∀ a b, M.mem a F → M.mem b F → cl M a = cl M b) :
    Emb M F r.v := by
  by_cases h : Pos M F
  · obtain ⟨a,ha⟩ := h
    have fin := cl_finite (size_finite (s a ha))
    have gen := generated fin (idempotent a)
    obtain ⟨j,sj⟩ := numbered (fin.down (basis_sub _))
    have lj := sj.mono (s _ ha) (inclusion (indispensable _))
    have pj : (0 : N M) < j := by
      apply positive_size sj
      obtain ⟨f,_,_,u⟩ := s _ ha
      have pa : Pos M a := u ▸ (pos_push f _).mpr ⟨_,pos⟩
      obtain ⟨x,hx⟩ := pa
      have t := sub_cl a _ hx
      rw [← gen] at t
      obtain ⟨b,sb,⟨z,hz⟩,_⟩ := (cl_iff _ _).mp t
      exact ⟨z,sb _ hz⟩
    obtain ⟨w,_,di,eq⟩ := sj
    have supp (b) (hb : M.mem b F) : M.sub b (cl M (push M w j.v)) := by
      rw [eq,gen,← const b a hb ha]
      exact sub_cl _
    have incl (b) (hb : M.mem b F) : M.sub (push M w j.v) b := by
      rw [eq,const a b ha hb]
      exact indispensable _
    have d := dmark j.v w (V.root M)
    refine Emb.comp (mkEmb (v:=fun b => img M b (mark M j.v w))
      (dimg (V.root M) (dmark _ _ (V.last _)))
      (fun b hb => encode di (supp b hb) (incl b hb) (s b hb)) ?_) (R.1 j pj lj)
    intro b c hb hc he
    exact image_cancel d (fun x y hx hy e => (mark_correct di hx).2.symm.trans
      ((congrArg _ e).trans (mark_correct di hy).2)) (supp _ hb) (supp _ hc) he
  · exact inclusion fun a ha => (h ⟨a,ha⟩).elim

def fiberSet (M : Model.{u}) (n S c y : M.obj) :=
  cut M (M.power S) fun a => Size M n a ∧ read M c a = y

theorem fiber_iff (n S c y a : M.obj) :
    M.mem a (fiberSet M n S c y) ↔ M.sub a S ∧ Size M n a ∧ read M c a = y := by
  rw [fiberSet,mem_cut _ (by repeat' first | with_reducible apply dsize | objstep),M.power_spec]

def Bounded (M : Model.{u}) (n S c r : M.obj) := ∀ y, Emb M (fiberSet M n S c y) r

theorem on_image {S : M.obj} (i : Distinct M S g) (s : M.sub b (push M g S))
    (sz : Size M n b) : ∃ a, M.sub a S ∧ Size M n a ∧ push M g a = b := by
  obtain ⟨a,sa,rfl⟩ := preimage g S b s
  obtain ⟨f,_,e⟩ := back i
  have di : Distinct M (push M g a) f := by
    intro x y hx hy eq
    obtain ⟨u,hu,rfl⟩ := (push_iff _ _ _).mp hx
    obtain ⟨v,hv,rfl⟩ := (push_iff _ _ _).mp hy
    rw [e _ (sa _ hu),e _ (sa _ hv)] at eq
    rw [eq]
  have inv : push M f (push M g a) = a := by
    apply M.ext
    intro x
    rw [push_iff]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨u,hu,rfl⟩ := (push_iff _ _ _).mp hy
      rwa [e _ (sa _ hu)]
    · exact fun hx => ⟨_,pushed g hx,(e _ (sa _ hx)).symm⟩
  exact ⟨a,sa,inv ▸ map_size sz di,rfl⟩

theorem simultaneous_bound (ad : AD M) {ord : M.obj} (wo : Well M T ord) (cnt : Family M T u F) :
    ∃ E, injection M E (hat M) (space M) ∧ UniformClosure M T u F E ∧
      ∀ i, M.mem i T → 0 < ar M u i → ∀ r, Formula M (ar M u i) r →
        Bounded M (ar M u i).v (push M E (hat M)) (read M F i) r.v := by
  obtain ⟨E,hE,h⟩ := simultaneous ad wo cnt
  refine ⟨E,hE,h,fun i hi pos r R y => ?_⟩
  let B := fiberSet M (ar M u i).v (push M E (hat M)) (read M F i) y
  obtain ⟨f,_,e⟩ := back (show Distinct M (hat M) E from hE.2.2)
  have rep (b) (hb : M.mem b B) :
      Local M (ar M u i).v (push M f b) ∧ push M E (push M f b) = b := by
    obtain ⟨sb,sz,_⟩ := (fiber_iff _ _ _ _ _).mp hb
    obtain ⟨a,sa,s,rfl⟩ := on_image (show Distinct M (hat M) E from hE.2.2) sb sz
    have inv : push M f (push M E a) = a := by
      apply M.ext
      intro x
      rw [push_iff]
      constructor
      · rintro ⟨z,hz,rfl⟩
        obtain ⟨u,hu,rfl⟩ := (push_iff _ _ _).mp hz
        rwa [e _ (sa _ hu)]
      · exact fun hx => ⟨_,pushed E hx,(e _ (sa _ hx)).symm⟩
    rw [inv]; exact ⟨⟨sa,s⟩,rfl⟩
  let C := img M B (push M f)
  have d := dpush (V.const f) (V.root M)
  refine Emb.comp (b:=C) (mkEmb d (fun x hx => (mem_img _ d _).mpr ⟨x,hx,rfl⟩)
    (fun x z hx hz eq => (rep _ hx).2.symm.trans ((congrArg _ eq).trans (rep _ hz).2)))
    (count_bound pos R ?_ ?_)
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := (mem_img _ d _).mp ha
    exact (rep _ hb).1.2
  · intro a b ha hb
    obtain ⟨x,hx,rfl⟩ := (mem_img _ d _).mp ha
    obtain ⟨z,hz,rfl⟩ := (mem_img _ d _).mp hb
    apply h i i hi hi _ _ (rep _ hx).1 (rep _ hz).1
    rw [(rep _ hx).2,(rep _ hz).2]
    exact ((fiber_iff _ _ _ _ _).mp hx).2.2.trans ((fiber_iff _ _ _ _ _).mp hz).2.2.symm

end IU324AD
