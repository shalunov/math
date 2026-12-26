import CERel
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def fiber (M : Model.{u}) (a r x : M.obj) := cut M a fun y => M.atPair r x y
def quot (M : Model.{u}) (a r : M.obj) := img M a (fiber M a r)
def graph (M : Model.{u}) (a : M.obj) (p : M.obj → M.obj) :=
  img M a fun x => M.ordered x (p x)

theorem at_graph (a x y : M.obj) {p : M.obj → M.obj}
    (d : V (base M) p) :
    M.atPair (graph M a p) x y ↔ M.mem x a ∧ y = p x := by
  unfold Sets.atPair graph
  rw [mem_img _ ((V.root M).ord d)]
  constructor
  · rintro ⟨u,h,e⟩
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩; exact ⟨_,h,rfl⟩
theorem read_graph {a x : M.obj} {p : M.obj → M.obj}
    (d : V (base M) p) (h : M.mem x a) : read M (graph M a p) x = p x :=
  pick_spec ((at_graph _ _ _ d).mpr ⟨h,rfl⟩) fun y e => ((at_graph _ _ y d).mp e).2

theorem dfiber (p : V A f) (q : V A g) (r : V A h) :
    V A (fun t => fiber M (f t) (g t) (h t)) := by unfold fiber; ob
theorem dquot (p : V A f) (q : V A g) : V A (fun t => quot M (f t) (g t)) := by
  unfold quot fiber; ob
theorem dgraph {p : Γ → M.obj → M.obj} (e : V A f)
    (d : V A.up (fun a => p a.1 a.2)) : V A (fun a => graph M (f a) (p a)) := by
  unfold graph; apply dimg e; exact (V.last _).ord d
syntax "qstep" : tactic
macro_rules
  | `(tactic| qstep) => `(tactic| first
    | objstep | with_reducible apply dfiber | with_reducible apply dquot
    | with_reducible apply dgraph | with_reducible apply dsmall)
macro "qo" : tactic => `(tactic| repeat' qstep)

variable {X Y Z : Form M} {r s t u v : M.obj}
theorem Link.fib (p : Link X Y r) :
    M.mem y (fiber M Y.car r x) ↔ M.atPair r x y := by
  unfold fiber; rw [mem_cut _ (by ob)]
  exact ⟨And.right,fun h => ⟨(p.at h).2,h⟩⟩
theorem Kernel.same (p : Kernel X r) (hx : M.mem x X.car) :
    fiber M X.car r x = fiber M X.car r y ↔ M.atPair r x y := by
  constructor
  · intro h
    have k := p.fib.mpr (p.refl _ hx)
    rw [h] at k
    exact p.sym (p.fib.mp k)
  · intro e
    apply M.ext; intro z; rw [p.fib,p.fib]
    exact ⟨fun h => p.trans (p.sym e) h,fun h => p.trans e h⟩
theorem mem_quot (a r z : M.obj) :
    M.mem z (quot M a r) ↔ ∃ x, M.mem x a ∧ z = fiber M a r x :=
  mem_img _ (f:=fiber M a r) (by qo) _
theorem Form.qsmall (X : Form M) (r : M.obj) : Small M (quot M X.car r) :=
  X.small.image (p:=fiber M X.car r) (by qo)

/-- A model object coding the graph ((class x,class y),class (x ∩ y)). -/
def qmeet (M : Model.{u}) (a r : M.obj) :=
  M.sUnion (img M a fun x => img M a fun y =>
    M.ordered (M.ordered (fiber M a r x) (fiber M a r y)) (fiber M a r (cap M x y)))
theorem qmeet_at (p : Kernel X r) (hx : M.mem x X.car) (hy : M.mem y X.car) :
    M.atPair (qmeet M X.car r) (M.ordered (fiber M X.car r x) (fiber M X.car r y)) z ↔
    z = fiber M X.car r (cap M x y) := by
  unfold qmeet Sets.atPair
  rw [M.union_spec]
  let w := fun a b => M.ordered (M.ordered (fiber M X.car r a) (fiber M X.car r b))
    (fiber M X.car r (cap M a b))
  have h := mem_img X.car (f:=fun a => img M X.car (w a)) (by unfold w; qo)
  have k (a) := mem_img X.car (f:=w a) (by unfold w; qo)
  constructor
  · rintro ⟨u,hu,e⟩
    obtain ⟨a,ha,rfl⟩ := (h _).mp hu
    obtain ⟨b,_,e'⟩ := (k a _).mp e
    obtain ⟨e₁,e₂⟩ := op_inj (M:=M) e'
    obtain ⟨l,m⟩ := op_inj (M:=M) e₁
    exact e₂.trans (((p.same (X.inf hx hy)).mpr
      (p.inf ((p.same hx).mp l) ((p.same hy).mp m))).symm)
  · rintro rfl
    exact ⟨_,(h _).mpr ⟨x,hx,rfl⟩,(k _ _).mpr ⟨y,hy,rfl⟩⟩

def induced (M : Model.{u}) (a b k l r : M.obj) :=
  rel M (quot M a k) (quot M b l) fun u v =>
    ∃ x y, M.atPair r x y ∧ u = fiber M a k x ∧ v = fiber M b l y
def Saturated (M : Model.{u}) (k l r : M.obj) :=
  ∀ x y x' y', M.atPair r x y → M.atPair k x x' → M.atPair l y y' → M.atPair r x' y'
def Sound (M : Model.{u}) (k l r : M.obj) :=
  ∀ x y x' y', M.atPair r x y → M.atPair r x' y' → (M.atPair k x x' ↔ M.atPair l y y')

theorem Link.inducedAt (_p : Link X Y r) (m : Kernel X s) (n : Kernel Y t)
    (sat : Saturated M s t r) (hx : M.mem x X.car) (hy : M.mem y Y.car) :
    M.atPair (induced M X.car Y.car s t r) (fiber M X.car s x) (fiber M Y.car t y)
      ↔ M.atPair r x y := by
  rw [induced,at_rel _ _ _ _ (by qo)]
  constructor
  · rintro ⟨_,_,a,b,e,i,j⟩
    exact sat _ _ _ _ e (m.sym ((m.same hx).mp i)) (n.sym ((n.same hy).mp j))
  · intro h
    exact ⟨(mem_quot _ _ _).mpr ⟨x,hx,rfl⟩,(mem_quot _ _ _).mpr ⟨y,hy,rfl⟩,x,y,h,rfl,rfl⟩

/-- A graph of an isomorphism with both the totality and uniqueness clauses
on both sides and with the actual model-coded meet operations. -/
structure Iso (M : Model.{u}) (a b j k r : M.obj) : Prop where
  typed : M.sub r (prod M a b)
  onto : ∀ y, M.mem y b → ∃ x, M.atPair r x y
  total : ∀ x, M.mem x a → ∃ y, M.atPair r x y
  unique : ∀ x y u v, M.atPair r x y → M.atPair r u v → (x = u ↔ y = v)
  inf : ∀ x y u v z w, M.atPair r x y → M.atPair r u v →
    M.atPair j (M.ordered x u) z → M.atPair k (M.ordered y v) w → M.atPair r z w

theorem Link.iso (p : Link X Y r) (m : Kernel X s) (n : Kernel Y t)
    (sat : Saturated M s t r) (sound : Sound M s t r) :
    Iso M (quot M X.car s) (quot M Y.car t) (qmeet M X.car s) (qmeet M Y.car t)
      (induced M X.car Y.car s t r) := by
  have ty : M.sub (induced M X.car Y.car s t r) (prod M (quot M X.car s) (quot M Y.car t)) :=
    rel_sub _ _ (by qo)
  have lift (i j) (h : M.atPair (induced M X.car Y.car s t r) i j) :
      ∃ a b, M.atPair r a b ∧ i = fiber M X.car s a ∧ j = fiber M Y.car t b := by
    unfold induced at h
    rw [at_rel _ _ _ _ (by qo)] at h
    exact h.2.2
  refine ⟨ty,?_,?_,?_,?_⟩
  · intro y hy; obtain ⟨b,hb,rfl⟩ := (mem_quot _ _ _).mp hy
    obtain ⟨a,h⟩ := p.right b hb
    exact ⟨_,(p.inducedAt m n sat (p.at h).1 hb).mpr h⟩
  · intro x hx; obtain ⟨a,ha,rfl⟩ := (mem_quot _ _ _).mp hx
    obtain ⟨b,h⟩ := p.left a ha
    exact ⟨_,(p.inducedAt m n sat ha (p.at h).2).mpr h⟩
  · intro x y u v e d
    obtain ⟨a,b,h,rfl,rfl⟩ := lift _ _ e
    obtain ⟨c,d',k,rfl,rfl⟩ := lift _ _ d
    rw [m.same (p.at h).1,n.same (p.at h).2]
    exact sound _ _ _ _ h k
  · intro x y u v z w e d f g
    obtain ⟨a,b,h,rfl,rfl⟩ := lift _ _ e
    obtain ⟨c,d',k,rfl,rfl⟩ := lift _ _ d
    rw [(qmeet_at m (p.at h).1 (p.at k).1).mp f,(qmeet_at n (p.at h).2 (p.at k).2).mp g]
    exact (p.inducedAt m n sat (X.inf (p.at h).1 (p.at k).1)
      (Y.inf (p.at h).2 (p.at k).2)).mpr (p.inf h k)

end CE321
