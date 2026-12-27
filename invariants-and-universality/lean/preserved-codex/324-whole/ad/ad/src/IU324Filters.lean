import IU324Faithful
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

variable {n w v r p q H : M.obj} {X Y : Form M}

theorem preimage (g a b : M.obj) (h : M.sub b (push M g a)) :
    ∃ d, M.sub d a ∧ push M g d = b := by
  obtain ⟨d,hd⟩ := sep a (p:=fun x => M.mem (read M g x) b) (by fo)
  refine ⟨d,fun x hx => ((hd x).mp hx).1,M.ext _ _ fun y => ?_⟩
  rw [push_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ((hd _).mp hx).2
  · intro hy
    obtain ⟨x,hx,rfl⟩ := (push_iff _ _ _).mp (h y hy)
    exact ⟨_,(hd _).mpr ⟨hx,hy⟩,rfl⟩

theorem pos_push (g a : M.obj) : Pos M (push M g a) ↔ Pos M a := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx,_⟩ := (push_iff _ _ _).mp hy
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩; exact ⟨_,pushed g hx⟩

theorem push_sub (g : M.obj) (h : M.sub a b) : M.sub (push M g a) (push M g b) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (push_iff _ _ _).mp hy
  exact pushed g (h _ hx)

theorem indexed_iff (w n x : M.obj) :
    M.mem x (cl M (push M w n)) ↔
      ∃ d, M.sub d n ∧ Pos M d ∧ x = meet M (push M w d) := by
  rw [cl_iff]
  constructor
  · rintro ⟨b,hb,pb,rfl⟩
    obtain ⟨d,h,rfl⟩ := preimage w n b hb
    exact ⟨_,h,(pos_push _ _).mp pb,rfl⟩
  · rintro ⟨d,hd,pd,rfl⟩
    exact ⟨_,push_sub w hd,(pos_push _ _).mpr pd,rfl⟩

theorem incidence (w : M.obj) (s : M.sub a n) (p : Pos M a) (z : M.obj) :
    M.mem z (meet M (push M w a)) ↔ M.sub a (col M n w z) := by
  rw [meet_iff ((pos_push _ _).mpr p)]
  constructor
  · exact fun h i hi => (mem_col _ _ _ _).mpr ⟨s _ hi,h _ (pushed w hi)⟩
  · intro h y hy
    obtain ⟨i,hi,rfl⟩ := (push_iff _ _ _).mp hy
    exact ((mem_col _ _ _ _).mp (h i hi)).2

theorem proper (X : Form M) (s : M.sub a X.n.v) (p : Pos M a) :
    ∃ y, M.mem y X.car ∧ y ≠ M.empty ∧ ∀ z, M.mem z X.car → (M.sub a z ↔ M.sub y z) := by
  have u : M.sub (above M X.car a) X.car := fun _ h => ((above_iff _ _ _).mp h).1
  obtain ⟨y,hy,lo⟩ := least (X.small.down u) ((above_iff _ _ _).mpr ⟨X.top,s⟩)
    (fun x z hx hz => (above_iff _ _ _).mpr ⟨X.inf (u _ hx) (u _ hz),
      fun i hi => (mem_cap _ _ _).mpr ⟨((above_iff _ _ _).mp hx).2 i hi,
        ((above_iff _ _ _).mp hz).2 i hi⟩⟩)
  have sy := ((above_iff _ _ _).mp hy).2
  refine ⟨y,u _ hy,?_,fun z hz => ⟨fun h => lo _ ((above_iff _ _ _).mpr ⟨hz,h⟩),
    fun h => subtrans sy h⟩⟩
  obtain ⟨i,hi⟩ := p
  exact fun eq => M.empty_spec i (eq ▸ sy i hi)

theorem pos_of_ne (h : a ≠ M.empty) : Pos M a := by
  by_contra no
  exact h (M.ext _ _ fun x => iff_of_false (fun hx => no ⟨x,hx⟩) (M.empty_spec _))

theorem meet_real (h : Tuple M n w) (s : M.sub a n) (p : Pos M a)
    (hz : M.mem z (meet M (push M w a))) : M.sub z M.omega := by
  obtain ⟨i,hi⟩ := p
  exact (M.power_spec _ _).mp ((h.2 i (s _ hi)).1 z
    ((meet_iff ((pos_push _ _).mpr ⟨i,hi⟩) z).mp hz _ (pushed w hi)))

/-- Exactly the inverse images of proper principal filters, including
the possibility that the inverse image itself is empty. -/
theorem filters (h : Presents X w) (x : M.obj) :
    M.mem x (cl M (push M w X.n.v)) ↔
      ∃ y, M.mem y X.car ∧ y ≠ M.empty ∧
        ∀ z, M.mem z x ↔ M.sub z M.omega ∧ M.sub y (col M X.n.v w z) := by
  rw [indexed_iff]
  constructor
  · rintro ⟨d,s,p,rfl⟩
    obtain ⟨y,hy,ne,eq⟩ := proper X s p
    refine ⟨y,hy,ne,fun z => ⟨fun hz => ?_,fun a => ?_⟩⟩
    · have t := meet_real h.1 s p hz
      exact ⟨t,(eq _ (col_mem h t)).mp ((incidence _ s p _).mp hz)⟩
    · exact (incidence _ s p _).mpr ((eq _ (col_mem h a.1)).mpr a.2)
  · rintro ⟨y,hy,ne,eq⟩
    have s := (M.power_spec _ _).mp (X.bounds _ hy)
    have p := pos_of_ne ne
    refine ⟨y,s,p,M.ext _ _ fun z => (eq z).trans ?_⟩
    exact ⟨fun a => (incidence _ s p _).mpr a.2,
      fun a => ⟨meet_real h.1 s p a,(incidence _ s p _).mp a⟩⟩

def BijLink (M : Model.{u}) (r : M.obj) :=
  ∀ x y z u, M.atPair r x y → M.atPair r z u → (x = z ↔ y = u)

theorem le_cap (x z : M.obj) : M.sub x z ↔ x = cap M x z :=
  ⟨fun h => subeq (fun i hi => (mem_cap _ _ _).mpr ⟨hi,h i hi⟩) (cap_sub _ _),
   fun h i hi => ((mem_cap _ _ _).mp ((congrArg (M.mem i) h).mp hi)).2⟩

theorem transport_sub (l : Link X Y r) (u : BijLink M r)
    (h : Presents X w) (k : Presents Y v) (link : ∀ z, M.sub z M.omega →
      M.atPair r (col M X.n.v w z) (col M Y.n.v v z)) :
    M.sub (cl M (push M w X.n.v)) (cl M (push M v Y.n.v)) := by
  intro x hx
  obtain ⟨y,hy,ne,eq⟩ := (filters h _).mp hx
  obtain ⟨b,hb⟩ := l.left _ hy
  refine (filters k _).mpr ⟨b,(l.at hb).2,fun t => ne ((u _ _ _ _ hb l.bot).mpr t),fun z => ?_⟩
  rw [eq]
  refine and_congr_right fun hz => ?_
  rw [le_cap,le_cap]
  exact u _ _ _ _ hb (l.inf hb (link z hz))

theorem transport (h : Presents X w) (k : Presents Y v)
    (m : Presentation X a J p) (n : Presentation Y b H q) (iso : Iso M a b J H r)
    (fp : Faithful X p) (fq : Faithful Y q)
    (t : ∀ z : Real M, M.atPair r (read M p (col M X.n.v w z.v))
      (read M q (col M Y.n.v v z.v))) :
    cl M (push M w X.n.v) = cl M (push M v Y.n.v) := by
  have l := iso_pull m n iso
  have u : BijLink M (pull M X.car Y.car p q r) := by
    intro i j k s ij ks
    obtain ⟨hi,hj,b₁⟩ := (at_pull _ _ _ _ _ _ _).mp ij
    obtain ⟨hk,hs,b₂⟩ := (at_pull _ _ _ _ _ _ _).mp ks
    have b₃ := iso.unique _ _ _ _ b₁ b₂
    exact ⟨fun e => fq _ _ hj hs (b₃.mp (congrArg _ e)),
      fun e => fp _ _ hi hk (b₃.mpr (congrArg _ e))⟩
  have pair (z) (hz : M.sub z M.omega) :
      M.atPair (pull M X.car Y.car p q r) (col M X.n.v w z) (col M Y.n.v v z) :=
    (at_pull _ _ _ _ _ _ _).mpr ⟨col_mem h hz,col_mem k hz,t ⟨z,hz⟩⟩
  exact subeq (transport_sub l u h k pair) (transport_sub l.rev
    (fun _ _ _ _ h' k' => (u _ _ _ _ (l.flipAt.mp h') (l.flipAt.mp k')).symm)
    k h (fun z hz => l.flipAt.mpr (pair z hz)))

end IU324AD
