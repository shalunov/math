import Orders621
import Readout621

open IU16410
namespace IU621
universe u

/-- Product topology on P × P. Equal-length cylinders form a basis. -/
def OpenSquare (M : Sets.{u}) (P O : M.obj) : Prop :=
  ∀ x y, M.mem x P → M.mem y P → M.atPair O x y →
    ∃ n, M.mem n M.omega ∧ ∀ a b, M.mem a P → M.mem b P →
      Near M x n a → Near M y n b → M.atPair O a b

def Nowhere (M : Sets.{u}) (P R : M.obj) : Prop :=
  ∀ x y n, M.mem x P → M.mem y P → M.mem n M.omega →
    ∃ a b m, M.mem a P ∧ M.mem b P ∧ M.mem m M.omega ∧ M.sub n m ∧
      Near M x n a ∧ Near M y n b ∧
      ∀ c d, M.mem c P → M.mem d P → Near M a m c → Near M b m d → ¬ M.atPair R c d

def Cover (M : Sets.{u}) (P F : M.obj) : Prop :=
  M.Map F M.omega (M.power (box M (Cantor M) (Cantor M))) ∧
    ∀ n, M.mem n M.omega → Nowhere M P (M.app F n)

/-- Only pairs in P² are tested. All covering sequences are internal. -/
def Thin (M : Sets.{u}) (P R : M.obj) : Prop :=
  ∃ F, Cover M P F ∧ ∀ x y, M.mem x P → M.mem y P → M.atPair R x y →
    ∃ n, M.mem n M.omega ∧ M.atPair (M.app F n) x y

def BP (M : Sets.{u}) (P R : M.obj) : Prop :=
  ∃ O F, OpenSquare M P O ∧ Cover M P F ∧
    ∀ x y, M.mem x P → M.mem y P → (∀ n, M.mem n M.omega → ¬ M.atPair (M.app F n) x y) →
      (M.atPair R x y ↔ M.atPair O x y)

def ContinuousCopy (M : Sets.{u}) (P j : M.obj) : Prop :=
  M.Map j (Cantor M) P ∧ M.InjOn j (Cantor M) ∧
    ∀ x n, M.mem x (Cantor M) → M.mem n M.omega → ∃ m, M.mem m M.omega ∧
      ∀ y, M.mem y (Cantor M) → Near M x m y → Near M (M.app j x) n (M.app j y)

/-- The two-cylinder form of Mycielski. Obtain a copy inside the
second cylinder and one point in the first, avoiding the cover on
the copy off its diagonal and on the cross pairs. -/
def Mycielski (M : Sets.{u}) : Prop :=
  ∀ P F, Perfect M P → Cover M P F →
    ∀ x y n, M.mem x P → M.mem y P → M.mem n M.omega →
      ∃ a j, M.mem a P ∧ Near M x n a ∧ ContinuousCopy M P j ∧
        (∀ z, M.mem z (Cantor M) → Near M y n (M.app j z) ∧
          ∀ l, M.mem l M.omega → ¬ M.atPair (M.app F l) a (M.app j z)) ∧
        ∀ z w, M.mem z (Cantor M) → M.mem w (Cantor M) → z ≠ w →
          ∀ l, M.mem l M.omega → ¬ M.atPair (M.app F l) (M.app j z) (M.app j w)

def RestrictedUnion (M : Sets.{u}) (k E P R : M.obj) : Prop :=
  (∀ t, M.mem t R → InSquare M P t) ∧
    ∀ x y, M.atPair R x y ↔ M.mem x P ∧ M.mem y P ∧
      ∃ i, M.mem i k ∧ M.atPair (M.app E i) x y

/-- Explicit outstanding regularity and ordered-union inputs. -/
structure Category (M : Sets.{u}) : Prop where
  bp : ∀ P R, Perfect M P → BP M P R
  union : ∀ k E P R, M.Ordinal k → M.Map E k (M.power (box M (Cantor M) (Cantor M))) →
    Perfect M P → RestrictedUnion M k E P R →
    (∀ i, M.mem i k → Thin M P (M.app E i)) → Thin M P R
  myc : Mycielski M

variable {M : Sets.{u}} {k E P R r x y n F a b j : M.obj}

theorem ZF.uncountable (h : ZF M) : ¬ M.AtMost (Cantor M) M.omega := by
  rintro ⟨f,hf,fi⟩
  let P := fun n => ∃ x, M.atPair f x n ∧ ¬ M.mem n x
  have dp : D1 M P := by
    intro C n hn
    unfold P
    apply Ctx.ex
    exact Ctx.conj (Ctx.edge h (Ctx.const _ _) C.head (Ctx.lift hn))
      (Ctx.neg (Ctx.mem (Ctx.lift hn) C.head))
  obtain ⟨d,hd⟩ := h.sep M.omega dp
  have real : M.mem d (Cantor M) := (h.power _ _).mpr (fun _ hi => ((hd _).mp hi).1)
  obtain ⟨hi,ei⟩ := hf.2 d real
  have ne : ¬ M.mem (M.app f d) d := by
    intro e
    obtain ⟨_,z,ez,nz⟩ := (hd _).mp e
    obtain ⟨hz,eq⟩ := h.map_eval hf ez
    exact nz ((fi z d hz real eq).symm ▸ e)
  exact ne ((hd _).mpr ⟨hi,d,ei,ne⟩)

theorem ContinuousCopy.uncountable (c : ContinuousCopy M P j) (h : ZF M)
    (small : M.AtMost a M.omega) : ¬ (∀ x, M.mem x (Cantor M) → M.mem (M.app j x) a) := by
  intro inside
  have mj : M.Map j (Cantor M) a := ⟨c.1.1,fun x hx => ⟨inside x hx,(c.1.2 x hx).2⟩⟩
  exact h.uncountable (h.trans ⟨j,mj,c.2.1⟩ small)

/-- Countable-section case of Kuratowski–Ulam. If the approximating open
set meets P² then a whole Cantor copy would lie in one countable section. -/
theorem ZF.thinSections (h : ZF M) (myc : Mycielski M) (pp : Perfect M P)
    (bp : BP M P R)
    (count : ∀ x, M.mem x P → ∃ a, M.AtMost a M.omega ∧
        ∀ y, M.mem y P → M.atPair R x y → M.mem y a) : Thin M P R := by
  obtain ⟨O,F,op,mf,eq⟩ := bp
  refine ⟨F,mf,?_⟩
  intro x y hx hy rel
  apply Classical.byContradiction
  intro no
  have o := (eq _ _ hx hy (fun i hi e => no ⟨i,hi,e⟩)).mp rel
  obtain ⟨n,hn,rect⟩ := op x y hx hy o
  obtain ⟨a,j,ha,ax,c,cross,_⟩ := myc P F pp mf x y n hx hy hn
  obtain ⟨b,sm,incl⟩ := count a ha
  apply c.uncountable h sm
  intro z hz
  have hb := (c.1.2 _ hz).1
  obtain ⟨by',avoid⟩ := cross z hz
  exact incl _ hb ((eq _ _ ha hb avoid).mpr (rect _ _ ha hb ax by'))

theorem Rows.thin (hr : Rows M k E) (h : ZF M) (cat : Category M)
    (pp : Perfect M P) (i) (hi : M.mem i k) : Thin M P (M.app E i) := by
  apply h.thinSections cat.myc pp (cat.bp _ _ pp)
  intro x hx
  obtain ⟨a,ha⟩ := h.makeClass (M.app E i) x
  exact ⟨a,(hr.equiv _ hi).small _ _ (pp.1 _ hx) ha,
    fun _ hy e => (ha _).mpr ⟨pp.1 _ hy,e⟩⟩

theorem Rows.union (hr : Rows M k E) (h : ZF M) (P : M.obj) :
    ∃ R, RestrictedUnion M k E P R := by
  let D := fun x y => ∃ i e, M.mem i k ∧ M.atPair E i e ∧ M.atPair e x y
  let T := fun t => ∃ x y, M.mem x P ∧ M.mem y P ∧ t = M.ordered x y ∧ D x y
  have dd : D2 M D := by
    intro C x y hx hy
    unfold D
    apply Ctx.ex
    apply Ctx.ex
    have i := Ctx.lift C.head
    have e := C.next.head
    exact Ctx.conj (Ctx.mem i (Ctx.const _ _)) (Ctx.conj (Ctx.edge h (Ctx.const _ _) i e)
      (Ctx.edge h e (Ctx.lift (Ctx.lift hx)) (Ctx.lift (Ctx.lift hy))))
  have dt : D1 M T := by
    intro C t ht
    unfold T
    apply Ctx.ex
    apply Ctx.ex
    have x := Ctx.lift C.head
    have y := C.next.head
    exact Ctx.conj (Ctx.mem x (Ctx.const _ _)) (Ctx.conj (Ctx.mem y (Ctx.const _ _))
      (Ctx.conj (Ctx.orderedEq h (Ctx.lift (Ctx.lift ht)) x y) (dd _ _ _ x y)))
  obtain ⟨R,hR⟩ := h.sep (box M P P) dt
  refine ⟨R,?_,?_⟩
  · intro t ht
    obtain ⟨_,x,y,hx,hy,e,_⟩ := (hR _).mp ht
    exact ⟨x,y,hx,hy,e⟩
  · intro x y
    constructor
    · intro edge
      obtain ⟨_,_,_,hx,hy,e,i,v,hi,ev,rel⟩ := (hR _).mp edge
      obtain ⟨rfl,rfl⟩ := h.ordered_inj e
      exact ⟨hx,hy,i,hi,by rw [(h.map_eval hr.sequence ev).2]; exact rel⟩
    · rintro ⟨hx,hy,i,hi,rel⟩
      exact (hR _).mpr ⟨h.in_box hx hy,x,y,hx,hy,rfl,i,_,hi,(hr.sequence.2 _ hi).2,rel⟩

theorem Rows.simultaneous (hr : Rows M k E) (h : ZF M) (cat : Category M)
    (pp : Perfect M P) :
    ∃ R j, RestrictedUnion M k E P R ∧ Thin M P R ∧ ContinuousCopy M P j ∧
      ∀ x y, M.mem x (Cantor M) → M.mem y (Cantor M) → x ≠ y →
        ∀ i, M.mem i k → ¬ M.atPair (M.app E i) (M.app j x) (M.app j y) := by
  obtain ⟨R,hr'⟩ := hr.union h P
  have thin := cat.union k E P R hr.ordinal hr.sequence pp hr' (hr.thin h cat pp)
  obtain ⟨F,mf,cover⟩ := thin
  obtain ⟨z,hz⟩ := pp.2.1
  obtain ⟨_,j,_,_,cj,_,apart⟩ := cat.myc P F pp mf z z M.empty hz hz h.zero
  refine ⟨R,j,hr',⟨F,mf,cover⟩,cj,?_⟩
  intro x y hx hy ne i hi rel
  have mx := (cj.1.2 _ hx).1
  have my := (cj.1.2 _ hy).1
  obtain ⟨l,hl,e⟩ := cover _ _ mx my ((hr'.2 _ _).mpr ⟨mx,my,i,hi,rel⟩)
  exact apart x y hx hy ne l hl e

theorem Rows.independent (hr : Rows M k E) (h : ZF M) (cat : Category M)
    (pp : Perfect M P) : Independent M k E P := by
  obtain ⟨_,j,_,_,c,e⟩ := hr.simultaneous h cat pp
  exact ⟨j,c.1,c.2.1,e⟩

end IU621
