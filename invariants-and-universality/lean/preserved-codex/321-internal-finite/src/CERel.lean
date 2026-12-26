import CEFinite
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

structure Form (M : Model.{u}) where
  n : N M
  car : M.obj
  bounds : M.sub car (M.power n.v)
  bot : M.mem M.empty car
  top : M.mem n.v car
  inf : ∀ {x y}, M.mem x car → M.mem y car → M.mem (cap M x y) car

theorem Form.small (X : Form M) : Small M X.car := (nsmall X.n).power.down X.bounds

def rel (M : Model.{u}) (a b : M.obj) (p : M.obj → M.obj → Prop) :=
  cut M (prod M a b) fun t => ∃ x y, t = M.ordered x y ∧ p x y

theorem at_rel {p : M.obj → M.obj → Prop} (a b x y : M.obj)
    (d : D (base M) (fun t => ∃ u v, t = M.ordered u v ∧ p u v)) :
    M.atPair (rel M a b p) x y ↔ M.mem x a ∧ M.mem y b ∧ p x y := by
  unfold Sets.atPair rel
  rw [mem_cut _ d]
  constructor
  · rintro ⟨h,u,v,e,k⟩
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    exact ⟨((at_prod _ _ _ _).mp h).1,((at_prod _ _ _ _).mp h).2,k⟩
  · rintro ⟨l,r,h⟩
    exact ⟨(at_prod _ _ _ _).mpr ⟨l,r⟩,x,y,rfl,h⟩

def diag (M : Model.{u}) (a : M.obj) := rel M a a Eq
def flip (M : Model.{u}) (a b r : M.obj) := rel M b a fun y x => M.atPair r x y
def mul (M : Model.{u}) (a b r s : M.obj) :=
  rel M a b fun x z => ∃ y, M.atPair r x y ∧ M.atPair s y z
def Refl (M : Model.{u}) (a r : M.obj) := ∀ x, M.mem x a → M.atPair r x x

structure Link (X Y : Form M) (r : M.obj) : Prop where
  typed : M.sub r (prod M X.car Y.car)
  bot : M.atPair r M.empty M.empty
  top : M.atPair r X.n.v Y.n.v
  left : ∀ x, M.mem x X.car → ∃ y, M.atPair r x y
  right : ∀ y, M.mem y Y.car → ∃ x, M.atPair r x y
  inf : ∀ {x y u v}, M.atPair r x y → M.atPair r u v → M.atPair r (cap M x u) (cap M y v)

variable {X Y Z W : Form M} {r s t : M.obj}
theorem Link.at (p : Link X Y r) (h : M.atPair r x y) : M.mem x X.car ∧ M.mem y Y.car :=
  (at_prod _ _ _ _).mp (p.typed _ h)
theorem Link.mono (p : Link X Y r)
    (h : ∀ x y, M.atPair r x y → M.atPair s x y) : M.sub r s := by
  intro z hz
  obtain ⟨x,y,_,_,rfl⟩ := (mem_prod _ _ _).mp (p.typed _ hz)
  exact h x y hz
theorem Link.ext (p : Link X Y r) (q : Link X Y s)
    (h : ∀ x y, M.atPair r x y ↔ M.atPair s x y) : r = s :=
  subeq (p.mono (fun x y => (h x y).mp)) (q.mono (fun x y => (h x y).mpr))
theorem rel_sub (a b : M.obj) {p : M.obj → M.obj → Prop}
    (d : D (base M) (fun t => ∃ u v, t = M.ordered u v ∧ p u v)) :
    M.sub (rel M a b p) (prod M a b) := fun z h => ((mem_cut _ d z).mp h).1

theorem at_diag (a x y : M.obj) :
    M.atPair (diag M a) x y ↔ M.mem x a ∧ x = y := by
  rw [diag,at_rel _ _ _ _ (by ob)]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,by rintro ⟨h,rfl⟩; exact ⟨h,h,rfl⟩⟩
theorem diag_link (X : Form M) : Link X X (diag M X.car) := by
  have d (x) (h : M.mem x X.car) := (at_diag X.car x x).mpr ⟨h,rfl⟩
  refine ⟨rel_sub _ _ (by ob),d _ X.bot,d _ X.top,fun x h => ⟨x,d _ h⟩,
    fun x h => ⟨x,d _ h⟩,?_⟩
  intro x y u v h k
  obtain ⟨hx,rfl⟩ := (at_diag _ _ _).mp h
  obtain ⟨hu,rfl⟩ := (at_diag _ _ _).mp k
  exact d _ (X.inf hx hu)

theorem Link.flipAt (p : Link X Y r) :
    M.atPair (flip M X.car Y.car r) y x ↔ M.atPair r x y := by
  rw [flip,at_rel _ _ _ _ (by ob)]
  exact ⟨fun h => h.2.2,fun h => ⟨(p.at h).2,(p.at h).1,h⟩⟩
theorem Link.rev (p : Link X Y r) : Link Y X (flip M X.car Y.car r) := by
  refine ⟨rel_sub _ _ (by ob),p.flipAt.mpr p.bot,p.flipAt.mpr p.top,?_,?_,?_⟩
  · intro y hy; obtain ⟨x,h⟩ := p.right _ hy; exact ⟨x,p.flipAt.mpr h⟩
  · intro x hx; obtain ⟨y,h⟩ := p.left _ hx; exact ⟨y,p.flipAt.mpr h⟩
  · exact fun h k => p.flipAt.mpr (p.inf (p.flipAt.mp h) (p.flipAt.mp k))

theorem Link.mulAt (p : Link X Y r) (q : Link Y Z s) :
    M.atPair (mul M X.car Z.car r s) x z ↔ ∃ y, M.atPair r x y ∧ M.atPair s y z := by
  rw [mul,at_rel _ _ _ _ (by ob)]
  exact ⟨fun h => h.2.2,fun ⟨y,h,k⟩ => ⟨(p.at h).1,(q.at k).2,y,h,k⟩⟩
theorem Link.comp (p : Link X Y r) (q : Link Y Z s) : Link X Z (mul M X.car Z.car r s) := by
  refine ⟨rel_sub _ _ (by ob),(p.mulAt q).mpr ⟨_,p.bot,q.bot⟩,
    (p.mulAt q).mpr ⟨_,p.top,q.top⟩,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,h⟩ := p.left x hx
    obtain ⟨z,k⟩ := q.left _ (p.at h).2
    exact ⟨z,(p.mulAt q).mpr ⟨y,h,k⟩⟩
  · intro z hz
    obtain ⟨y,k⟩ := q.right z hz
    obtain ⟨x,h⟩ := p.right _ (q.at k).1
    exact ⟨x,(p.mulAt q).mpr ⟨y,h,k⟩⟩
  · intro a b c d h k
    obtain ⟨x,l,r⟩ := (p.mulAt q).mp h
    obtain ⟨y,u,v⟩ := (p.mulAt q).mp k
    exact (p.mulAt q).mpr ⟨_,p.inf l u,q.inf r v⟩

structure Kernel (X : Form M) (r : M.obj) : Prop extends Link X X r where
  refl : Refl M X.car r
  sym : ∀ {x y}, M.atPair r x y → M.atPair r y x
  trans : ∀ {x y z}, M.atPair r x y → M.atPair r y z → M.atPair r x z

/-- Multiplication of the entire internally finite family of reflexive
accepted relations. Enlarging the factors from equivalences to reflexive
relations makes the resulting maximal product idempotent immediately. -/
theorem kernel_exists (X : Form M) (Acc : M.obj → Prop) (defn : D (base M) Acc)
    (valid : ∀ r, Acc r → Link X X r) (ident : Acc (diag M X.car))
    (rev : ∀ r, Acc r → Acc (flip M X.car X.car r))
    (comp : ∀ r s, Acc r → Acc s → Acc (mul M X.car X.car r s)) :
    ∃ r, Kernel X r ∧ Acc r ∧ (∀ s, Acc s → Refl M X.car s → M.sub s r) ∧
      mul M X.car X.car r r = r := by
  have dd : D (base M) (fun s => Acc s ∧ Refl M X.car s) := by
    apply D.and defn; unfold Refl; ob
  obtain ⟨F,h⟩ := sep (M.power (prod M X.car X.car)) dd
  have hF : Small M F :=
    (X.small.product X.small).power.down (fun x hx => ((h _).mp hx).1)
  have f (s) : M.mem s F ↔ Acc s ∧ Refl M X.car s :=
    (h s).trans ⟨And.right,fun e => ⟨(M.power_spec _ _).mpr (valid s e.1).typed,e⟩⟩
  have pr (r s) (e : M.mem r F) (t : M.mem s F) :
      M.mem (mul M X.car X.car r s) F ∧ M.sub r (mul M X.car X.car r s) ∧
      M.sub s (mul M X.car X.car r s) := by
    obtain ⟨u,m⟩ := (f _).mp e
    obtain ⟨v,n⟩ := (f _).mp t
    have p := valid _ u
    have q := valid _ v
    exact ⟨(f _).mpr ⟨comp _ _ u v,fun x hx => (p.mulAt q).mpr ⟨x,m x hx,n x hx⟩⟩,
      p.mono fun _ y k => (p.mulAt q).mpr ⟨y,k,n _ (p.at k).2⟩,
      q.mono fun x _ k => (p.mulAt q).mpr ⟨x,m _ (q.at k).1,k⟩⟩
  have idF := (f _).mpr ⟨ident,fun x hx => (at_diag _ _ _).mpr ⟨hx,rfl⟩⟩
  obtain ⟨r,e,big⟩ := greatest hF idF fun x y hx hy => ⟨_,pr _ _ hx hy⟩
  obtain ⟨u,m⟩ := (f _).mp e
  have p := valid _ u
  have rr := pr _ _ e e
  have i := big _ rr.1
  have j := big _ ((f _).mpr ⟨rev _ u,fun x hx => p.flipAt.mpr (m _ hx)⟩)
  exact ⟨r,⟨p,m,fun h => j _ (p.flipAt.mpr h),fun h k => i _ ((p.mulAt p).mpr ⟨_,h,k⟩)⟩,
    u,fun s d w => big _ ((f s).mpr ⟨d,w⟩),subeq i rr.2.1⟩

end CE321
