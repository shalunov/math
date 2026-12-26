import CESupply
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def Contains (M : Model.{u}) (n w a : M.obj) :=
  M.mem M.empty a ∧ M.mem n a ∧
  (∀ x y, M.mem x a → M.mem y a → M.mem (cap M x y) a) ∧
  ∀ r, M.sub r M.omega → M.mem (col M n w r) a
def shape (M : Model.{u}) (n w : M.obj) :=
  cut M (M.power n) fun x => ∀ a, Contains M n w a → M.mem x a
def Meets (M : Model.{u}) (n m w v b : M.obj) :=
  M.atPair b M.empty M.empty ∧ M.atPair b n m ∧
  (∀ x y u z, M.atPair b x y → M.atPair b u z → M.atPair b (cap M x u) (cap M y z)) ∧
  ∀ r, M.sub r M.omega → M.atPair b (col M n w r) (col M m v r)
def joint (M : Model.{u}) (n m w v : M.obj) :=
  cut M (prod M (shape M n w) (shape M m v)) fun x => ∀ b, Meets M n m w v b → M.mem x b

theorem dcont (p : V A f) (q : V A g) (r : V A h) :
    D A (fun i => Contains M (f i) (g i) (h i)) := by unfold Contains; so
theorem dshape (p : V A f) (q : V A g) :
    V A (fun i => shape M (f i) (g i)) := by
  unfold shape; apply dcut; · so
  apply D.all; apply D.imp; · apply dcont <;> so
  so
theorem dmeets (p : V A f) (q : V A g) (r : V A h) (s : V A k) (t : V A l) :
    D A (fun i => Meets M (f i) (g i) (h i) (k i) (l i)) := by unfold Meets; so
syntax "shstep" : tactic
macro_rules
  | `(tactic| shstep) => `(tactic| first
    | sstep | with_reducible apply dcont | with_reducible apply dshape
    | with_reducible apply dmeets)
macro "shp" : tactic => `(tactic| repeat' shstep)
theorem djoint (p : V A f) (q : V A g) (r : V A h) (s : V A k) :
    V A (fun i => joint M (f i) (g i) (h i) (k i)) := by unfold joint; shp
variable {n m w v r : M.obj}
theorem mem_shape (n w x : M.obj) : M.mem x (shape M n w) ↔
    M.sub x n ∧ ∀ a, Contains M n w a → M.mem x a := by
  rw [shape,mem_cut _ (by shp),M.power_spec]
theorem cap_sub (x y : M.obj) : M.sub (cap M x y) x :=
  fun _ h => ((mem_cap _ _ _).mp h).1
theorem col_sub (n w r : M.obj) : M.sub (col M n w r) n :=
  fun _ h => ((mem_col _ _ _ _).mp h).1
theorem in_shape (n w : M.obj) : Contains M n w (shape M n w) := by
  refine ⟨(mem_shape _ _ _).mpr ⟨emsub _,fun _ e => e.1⟩,
    (mem_shape _ _ _).mpr ⟨subrefl _,fun _ e => e.2.1⟩,?_,
    fun r _h => (mem_shape _ _ _).mpr ⟨col_sub _ _ _,fun _ e => e.2.2.2 _ _h⟩⟩
  intro a b ha hb
  obtain ⟨l,i⟩ := (mem_shape _ _ _).mp ha
  have j := ((mem_shape _ _ _).mp hb).2
  exact (mem_shape _ _ _).mpr ⟨subtrans (cap_sub _ _) l,
    fun t e => e.2.2.1 _ _ (i t e) (j t e)⟩
def actual (n : N M) (w : M.obj) : Form M where
  n := n
  car := shape M n.v w
  bounds := fun _ h => (M.power_spec _ _).mpr ((mem_shape _ _ _).mp h).1
  bot := (in_shape _ _).1
  top := (in_shape _ _).2.1
  inf := (in_shape _ _).2.2.1 _ _

theorem mem_joint (n m w v x : M.obj) : M.mem x (joint M n m w v) ↔
    M.mem x (prod M (shape M n w) (shape M m v)) ∧
    ∀ b, Meets M n m w v b → M.mem x b := by
  rw [joint,mem_cut _ (by shp)]
theorem at_joint (n m w v x y : M.obj) : M.atPair (joint M n m w v) x y ↔
    M.mem x (shape M n w) ∧ M.mem y (shape M m v) ∧
    ∀ b, Meets M n m w v b → M.atPair b x y := by
  change M.mem _ _ ↔ _
  rw [mem_joint,← and_assoc]
  exact and_congr_left' (at_prod _ _ _ _)
theorem in_joint (n m w v : M.obj) : Meets M n m w v (joint M n m w v) := by
  have p := in_shape n w
  have q := in_shape m v
  refine ⟨(at_joint _ _ _ _ _ _).mpr ⟨p.1,q.1,fun _ h => h.1⟩,
    (at_joint _ _ _ _ _ _).mpr ⟨p.2.1,q.2.1,fun _ h => h.2.1⟩,?_,
    fun r hr => (at_joint _ _ _ _ _ _).mpr
      ⟨p.2.2.2 _ hr,q.2.2.2 _ hr,fun _ h => h.2.2.2 _ hr⟩⟩
  intro a b c d h t
  obtain ⟨e,f,g⟩ := (at_joint _ _ _ _ _ _).mp h
  obtain ⟨j,k,l⟩ := (at_joint _ _ _ _ _ _).mp t
  exact (at_joint _ _ _ _ _ _).mpr ⟨p.2.2.1 _ _ e j,q.2.2.1 _ _ f k,
    fun u hu => hu.2.2.1 _ _ _ _ (g u hu) (l u hu)⟩

theorem projects (e : Meets M n m w v r) :
    (∀ x, M.mem x (shape M n w) → ∃ y, M.atPair r x y) ∧
    (∀ y, M.mem y (shape M m v) → ∃ x, M.atPair r x y) := by
  obtain ⟨l,hl⟩ := sep (shape M n w) (p:=fun x => ∃ y, M.atPair r x y) (by so)
  obtain ⟨u,hu⟩ := sep (shape M m v) (p:=fun y => ∃ x, M.atPair r x y) (by so)
  have p := in_shape n w
  have q := in_shape m v
  have s : Contains M n w l := by
    refine ⟨(hl _).mpr ⟨p.1,_,e.1⟩,(hl _).mpr ⟨p.2.1,_,e.2.1⟩,?_,
      fun t h => (hl _).mpr ⟨p.2.2.2 _ h,_,e.2.2.2 _ h⟩⟩
    intro a b h k
    obtain ⟨i,_,f⟩ := (hl _).mp h
    obtain ⟨j,_,g⟩ := (hl _).mp k
    exact (hl _).mpr ⟨p.2.2.1 _ _ i j,_,e.2.2.1 _ _ _ _ f g⟩
  have t : Contains M m v u := by
    refine ⟨(hu _).mpr ⟨q.1,_,e.1⟩,(hu _).mpr ⟨q.2.1,_,e.2.1⟩,?_,
      fun z h => (hu _).mpr ⟨q.2.2.2 _ h,_,e.2.2.2 _ h⟩⟩
    intro a b h k
    obtain ⟨i,_,f⟩ := (hu _).mp h
    obtain ⟨j,_,g⟩ := (hu _).mp k
    exact (hu _).mpr ⟨q.2.2.1 _ _ i j,_,e.2.2.1 _ _ _ _ f g⟩
  exact ⟨fun _ h => ((hl _).mp (((mem_shape _ _ _).mp h).2 l s)).2,
    fun _ h => ((hu _).mp (((mem_shape _ _ _).mp h).2 u t)).2⟩

theorem joint_link (n m : N M) (w v : M.obj) :
    Link (actual n w) (actual m v) (joint M n.v m.v w v) := by
  have e := in_joint n.v m.v w v
  exact ⟨fun _ h => ((mem_joint _ _ _ _ _).mp h).1,e.1,e.2.1,
    (projects e).1,(projects e).2,fun h k => e.2.2.1 _ _ _ _ h k⟩

variable {X Y : Form M}
def Hits (M : Model.{u}) (n m w v s : M.obj) :=
  ∀ z, M.sub z M.omega → M.atPair s (col M n w z) (col M m v z)
theorem Link.test (p : Link X Y r) (w v : M.obj) :
    M.sub (joint M X.n.v Y.n.v w v) r ↔ Hits M X.n.v Y.n.v w v r := by
  exact ⟨fun h _ he => h _ ((in_joint _ _ _ _).2.2.2 _ he),
    fun h _ he => ((mem_joint _ _ _ _ _).mp he).2 r
      ⟨p.bot,p.top,fun _ _ _ _ => p.inf,h⟩⟩

theorem Link.exactShape (p : Link X Y r) (hits : Hits M X.n.v Y.n.v w v r)
    (all : ∀ x y, M.atPair r x y → ∃ z, M.sub z M.omega ∧
      col M X.n.v w z = x ∧ col M Y.n.v v z = y) :
    joint M X.n.v Y.n.v w v = r ∧ shape M X.n.v w = X.car ∧ shape M Y.n.v v = Y.car := by
  have e := in_joint X.n.v Y.n.v w v
  refine ⟨subeq ((p.test _ _).mpr hits) (p.mono ?_),subeq ?_ ?_,subeq ?_ ?_⟩
  · intro x y h; obtain ⟨z,hz,rfl,rfl⟩ := all _ _ h; exact e.2.2.2 _ hz
  · exact fun _ h => ((mem_shape _ _ _).mp h).2 X.car
      ⟨X.bot,X.top,fun _ _ => X.inf,fun _ hz => (p.at (hits _ hz)).1⟩
  · intro x h; obtain ⟨y,k⟩ := p.left x h; obtain ⟨z,hz,rfl,_⟩ := all _ _ k
    exact (in_shape _ _).2.2.2 _ hz
  · exact fun _ h => ((mem_shape _ _ _).mp h).2 Y.car
      ⟨Y.bot,Y.top,fun _ _ => Y.inf,fun _ hz => (p.at (hits _ hz)).2⟩
  · intro y h; obtain ⟨x,k⟩ := p.right y h; obtain ⟨z,hz,_,rfl⟩ := all _ _ k
    exact (in_shape _ _).2.2.2 _ hz

end CE321
