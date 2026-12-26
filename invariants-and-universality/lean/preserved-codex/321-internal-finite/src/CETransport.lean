import CEIndex
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- An arbitrary presentation of a meet quotient. Only values of q on
the carrier matter. J is the graph of the target binary operation. -/
structure Presentation (X : Form M) (a J q : M.obj) : Prop where
  typed : ∀ x, M.mem x X.car → M.mem (read M q x) a
  onto : ∀ z, M.mem z a → ∃ x, M.mem x X.car ∧ read M q x = z
  law : ∀ x y, M.mem x X.car → M.mem y X.car → ∀ t,
    M.atPair J (M.ordered (read M q x) (read M q y)) t ↔ t = read M q (cap M x y)

variable {X Y Z : Form M} {r s t J H L p q d : M.obj}
theorem Presentation.finite (m : Presentation X a J p) : Small M a := by
  have u : V (base M) (read M p) := by qo
  apply (X.small.image u).down
  intro z hz
  obtain ⟨x,hx,h⟩ := m.onto z hz
  exact (mem_img _ u _).mpr ⟨x,hx,h.symm⟩
theorem canonicalPresentation (p : Kernel X r) :
    Presentation X (quot M X.car r) (qmeet M X.car r) (graph M X.car (fiber M X.car r)) := by
  have e : V (base M) (fiber M X.car r) := by qo
  constructor
  · intro x hx; rw [read_graph e hx]; exact (mem_quot _ _ _).mpr ⟨x,hx,rfl⟩
  · intro z hz; obtain ⟨x,hx,rfl⟩ := (mem_quot _ _ _).mp hz; exact ⟨x,hx,read_graph e hx⟩
  · intro x y hx hy z
    rw [read_graph e hx,read_graph e hy,read_graph e (X.inf hx hy)]
    exact qmeet_at p hx hy

def pull (M : Model.{u}) (A B p q r : M.obj) :=
  rel M A B fun x y => M.atPair r (read M p x) (read M q y)
theorem at_pull (A B p q r x y : M.obj) : M.atPair (pull M A B p q r) x y ↔
    M.mem x A ∧ M.mem y B ∧ M.atPair r (read M p x) (read M q y) :=
  at_rel _ _ _ _ (by ob)
theorem Iso.ends (e : Iso M a b J H r) (h : M.atPair r x y) :
    M.mem x a ∧ M.mem y b := (at_prod _ _ _ _).mp (e.typed _ h)

theorem iso_pull (m : Presentation X a J p) (n : Presentation Y b H q) (e : Iso M a b J H r) :
    Link X Y (pull M X.car Y.car p q r) := by
  let R := pull M X.car Y.car p q r
  have left (x) (h : M.mem x X.car) : ∃ y, M.atPair R x y := by
    obtain ⟨z,t⟩ := e.total _ (m.typed _ h)
    obtain ⟨y,hy,rfl⟩ := n.onto z (e.ends t).2
    exact ⟨_,(at_pull _ _ _ _ _ _ _).mpr ⟨h,hy,t⟩⟩
  have right (y) (h : M.mem y Y.car) : ∃ x, M.atPair R x y := by
    obtain ⟨z,t⟩ := e.onto _ (n.typed _ h)
    obtain ⟨x,hx,rfl⟩ := m.onto z (e.ends t).1
    exact ⟨_,(at_pull _ _ _ _ _ _ _).mpr ⟨hx,h,t⟩⟩
  have inf {x y u v} (h : M.atPair R x y) (k : M.atPair R u v) :
      M.atPair R (cap M x u) (cap M y v) := by
    obtain ⟨l,j,h'⟩ := (at_pull _ _ _ _ _ _ _).mp h
    obtain ⟨f,g,k'⟩ := (at_pull _ _ _ _ _ _ _).mp k
    exact (at_pull _ _ _ _ _ _ _).mpr ⟨X.inf l f,Y.inf j g,
      e.inf _ _ _ _ _ _ h' k' ((m.law _ _ l f _).mpr rfl) ((n.law _ _ j g _).mpr rfl)⟩
  refine ⟨rel_sub _ _ (by ob),?_,?_,left,right,fun h k => inf h k⟩
  · obtain ⟨y,h⟩ := left _ X.bot
    obtain ⟨x,k⟩ := right _ Y.bot
    have t := inf h k
    rwa [cap_eq (emsub x),cap_symm,cap_eq (emsub y)] at t
  · obtain ⟨y,h⟩ := left _ X.top
    obtain ⟨x,k⟩ := right _ Y.top
    obtain ⟨_,hy,h'⟩ := (at_pull _ _ _ _ _ _ _).mp h
    obtain ⟨hx,_,k'⟩ := (at_pull _ _ _ _ _ _ _).mp k
    have t := inf h k
    rw [cap_symm,cap_eq ((M.power_spec _ _).mp (X.bounds _ hx)),
      cap_eq ((M.power_spec _ _).mp (Y.bounds _ hy))] at t
    have eq := (e.unique _ _ _ _ ((at_pull _ _ _ _ _ _ _).mp t).2.2 k').mp rfl
    exact (at_pull _ _ _ _ _ _ _).mpr ⟨X.top,Y.top,by rwa [← eq]⟩

theorem pull_diag (m : Presentation X a J p) (hx : M.mem x X.car) (hy : M.mem y X.car) :
    M.atPair (pull M X.car X.car p p (diag M a)) x y ↔ read M p x = read M p y := by
  rw [at_pull,at_diag,and_iff_right hx,and_iff_right hy,and_iff_right (m.typed _ hx)]
theorem pull_kernel (m : Presentation X a J p) (i : Iso M a a J J (diag M a)) :
    Kernel X (pull M X.car X.car p p (diag M a)) := by
  have e := iso_pull m m i
  refine ⟨e,fun _ h => (pull_diag m h h).mpr rfl,?_,?_⟩
  · intro x y h; obtain ⟨hx,hy⟩ := e.at h
    exact (pull_diag m hy hx).mpr ((pull_diag m hx hy).mp h).symm
  · intro x y z h k
    obtain ⟨hx,hy⟩ := e.at h
    have hz := (e.at k).2
    exact (pull_diag m hx hz).mpr (((pull_diag m hx hy).mp h).trans ((pull_diag m hy hz).mp k))

theorem pull_sound (m : Presentation X a J p) (n : Presentation Y b H q) (e : Iso M a b J H r) :
    Sound M (pull M X.car X.car p p (diag M a)) (pull M Y.car Y.car q q (diag M b))
      (pull M X.car Y.car p q r) := by
  intro x y u v h k
  obtain ⟨hx,hy,l⟩ := (at_pull _ _ _ _ _ _ _).mp h
  obtain ⟨hu,hv,t⟩ := (at_pull _ _ _ _ _ _ _).mp k
  rw [pull_diag m hx hu,pull_diag n hy hv]
  exact e.unique _ _ _ _ l t
theorem pull_sat (m : Presentation X a J p) (n : Presentation Y b H q) (r : M.obj) :
    Saturated M (pull M X.car X.car p p (diag M a)) (pull M Y.car Y.car q q (diag M b))
      (pull M X.car Y.car p q r) := by
  intro x y u v h l k
  obtain ⟨hx,hy,e⟩ := (at_pull _ _ _ _ _ _ _).mp h
  have hu := ((at_pull _ _ _ _ _ _ _).mp l).2.1
  have hv := ((at_pull _ _ _ _ _ _ _).mp k).2.1
  rw [(pull_diag m hx hu).mp l,(pull_diag n hy hv).mp k] at e
  exact (at_pull _ _ _ _ _ _ _).mpr ⟨hu,hv,e⟩

theorem pull_rev (m : Presentation X a J p) (n : Presentation Y b H q)
    (e : Iso M a b J H r) (v : Iso M b a H J (flip M a b r)) :
    flip M X.car Y.car (pull M X.car Y.car p q r) = pull M Y.car X.car q p (flip M a b r) := by
  have h := iso_pull m n e
  apply h.rev.ext (iso_pull n m v)
  intro x y; rw [h.flipAt,at_pull,at_pull,flip,at_rel _ _ _ _ (by ob)]
  exact ⟨fun ⟨l,k,z⟩ => ⟨k,l,n.typed _ k,m.typed _ l,z⟩,
    fun ⟨k,l,_,_,z⟩ => ⟨l,k,z⟩⟩
theorem pull_comp (m : Presentation X a J p) (n : Presentation Y b H q)
    (o : Presentation Z c L d) (e : Iso M a b J H r) (f : Iso M b c H L s)
    (g : Iso M a c J L (mul M a c r s)) :
    mul M X.car Z.car (pull M X.car Y.car p q r) (pull M Y.car Z.car q d s) =
      pull M X.car Z.car p d (mul M a c r s) := by
  have h := iso_pull m n e
  have k := iso_pull n o f
  apply (h.comp k).ext (iso_pull m o g)
  intro x z; rw [h.mulAt k,at_pull,mul,at_rel _ _ _ _ (by ob)]
  constructor
  · rintro ⟨y,l,t⟩
    obtain ⟨hx,_,u⟩ := (at_pull _ _ _ _ _ _ _).mp l
    obtain ⟨_,hz,v⟩ := (at_pull _ _ _ _ _ _ _).mp t
    exact ⟨hx,hz,m.typed _ hx,o.typed _ hz,_,u,v⟩
  · rintro ⟨hx,hz,_,_,y,l,t⟩
    obtain ⟨w,hw,rfl⟩ := n.onto y (e.ends l).2
    exact ⟨w,(at_pull _ _ _ _ _ _ _).mpr ⟨hx,hw,l⟩,(at_pull _ _ _ _ _ _ _).mpr ⟨hw,hz,t⟩⟩
end CE321
