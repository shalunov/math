import Rows621
open IU16410
namespace IU621
universe u

def Selection (M : Sets.{u}) (S : M.obj) : Prop :=
  ∃ s, M.Map s S (Cantor M) ∧ ∀ a, M.mem a S → M.mem (M.app s a) a

def Classifiable (M : Sets.{u}) (k E : M.obj) : Prop :=
  ∀ i, M.mem i k → ∀ r, Row M E i r → M.AtMost r (Cantor M)

def Paired (M : Sets.{u}) (d : M.obj) : Prop :=
  ∀ t, M.mem t d → ∃ i x, t = M.ordered i x

def Preserves (M : Sets.{u}) (d f : M.obj) : Prop :=
  ∀ i x, M.atPair d i x → ∃ y, M.app f (M.ordered i x) = M.ordered i y

def TaggedInj (M : Sets.{u}) (a b : M.obj) : Prop :=
  ∃ f, M.Map f a b ∧ M.InjOn f a ∧ Preserves M a f

def TaggedBij (M : Sets.{u}) (a b : M.obj) : Prop :=
  ∃ f, M.Map f a b ∧ M.InjOn f a ∧ M.Onto f a b ∧ Preserves M a f

def D3 (M : Sets.{u}) (R : M.obj → M.obj → M.obj → Prop) : Prop :=
  ∀ (C : Ctx M) (i x y : C.env → M.obj), C.Var i → C.Var x → C.Var y →
    C.Pred (fun t => R (i t) (x t) (y t))

variable {M : Sets.{u}} {k E i j a b e x y S P q d p r : M.obj}

theorem Tagged.paired (hd : Tagged M k E P d) : Paired M d := by
  intro t ht
  obtain ⟨i,x,_,_,_,he⟩ := (hd t).mp ht
  exact ⟨i,x,he⟩

theorem Product.paired (hp : Product M a b p) : Paired M p := by
  intro t ht
  obtain ⟨i,x,_,_,he⟩ := (hp t).mp ht
  exact ⟨i,x,he⟩

theorem Tagged.pair (hd : Tagged M k E P d) (h : ZF M) :
    M.atPair d i a ↔ M.mem i k ∧ RowClass M E i a ∧ ∃ x, M.mem x a ∧ M.mem x P := by
  refine ⟨fun ht => ?_,fun ⟨hi,ha,hx⟩ => (hd _).mpr ⟨i,a,hi,ha,hx,rfl⟩⟩
  obtain ⟨_,_,hi,ha,hx,he⟩ := (hd _).mp ht
  obtain ⟨rfl,rfl⟩ := h.ordered_inj he
  exact ⟨hi,ha,hx⟩

theorem Product.pair (hp : Product M a b p) (h : ZF M) :
    M.atPair p x y ↔ M.mem x a ∧ M.mem y b := by
  refine ⟨fun ht => ?_,fun ⟨hx,hy⟩ => (hp _).mpr ⟨x,y,hx,hy,rfl⟩⟩
  obtain ⟨_,_,hx,hy,he⟩ := (hp _).mp ht
  obtain ⟨rfl,rfl⟩ := h.ordered_inj he
  exact ⟨hx,hy⟩

theorem ZF.taggedInj (h : ZF M) (a b : M.obj) (pa : Paired M a)
    {R : M.obj → M.obj → M.obj → Prop} (dr : D3 M R)
    (total : ∀ i x, M.atPair a i x → ∃ y, M.atPair b i y ∧ R i x y)
    (single : ∀ i x y z, M.atPair a i x → M.atPair b i y → M.atPair b i z →
      R i x y → R i x z → y = z)
    (inj : ∀ i x z y, M.atPair a i x → M.atPair a i z → M.atPair b i y →
      R i x y → R i z y → x = z) : TaggedInj M a b := by
  let F := fun t u => ∃ i x y, t = M.ordered i x ∧ u = M.ordered i y ∧ R i x y
  have df : D2 M F := by
    intro C t u ht hu
    unfold F
    apply Ctx.ex
    apply Ctx.ex
    apply Ctx.ex
    have hi := Ctx.lift (Ctx.lift C.head)
    have hx := Ctx.lift C.next.head
    have hy := C.next.next.head
    exact Ctx.conj (Ctx.orderedEq h (Ctx.lift (Ctx.lift (Ctx.lift ht))) hi hx)
      (Ctx.conj (Ctx.orderedEq h (Ctx.lift (Ctx.lift (Ctx.lift hu))) hi hy)
        (dr _ _ _ _ hi hx hy))
  have funF (t) (ht : M.mem t a) :
      ∃ u, M.mem u b ∧ F t u ∧ ∀ w, M.mem w b → F t w → w = u := by
    obtain ⟨i,x,rfl⟩ := pa _ ht
    obtain ⟨y,hy,rel⟩ := total _ _ ht
    refine ⟨_,hy,⟨i,x,y,rfl,rfl,rel⟩,?_⟩
    rintro w hw ⟨j,z,v,he,rfl,rel'⟩
    obtain ⟨rfl,rfl⟩ := h.ordered_inj he
    exact congrArg (M.ordered i) (single _ _ _ _ ht hw hy rel' rel)
  obtain ⟨f,hf,hf'⟩ := h.graph _ _ df funF
  refine ⟨f,hf,?_,?_⟩
  · intro t u ht hu eq
    obtain ⟨i,x,y,rfl,ey,hy⟩ := hf' _ ht
    obtain ⟨j,z,w,rfl,ew,hw⟩ := hf' _ hu
    obtain ⟨rfl,rfl⟩ := h.ordered_inj (ey.symm.trans (eq.trans ew))
    have hb := (hf.2 _ ht).1
    rw [ey] at hb
    exact congrArg (M.ordered i) (inj _ _ _ _ ht hu hb hy hw)
  · intro i x hx
    obtain ⟨j,z,y,he,ey,_⟩ := hf' _ hx
    obtain ⟨rfl,rfl⟩ := h.ordered_inj he
    exact ⟨y,ey⟩

theorem ZF.taggedBij (h : ZF M) (pb : Paired M b)
    (u : TaggedInj M a b) (v : TaggedInj M b a) : TaggedBij M a b := by
  obtain ⟨f,hf,fi,fp⟩ := u
  obtain ⟨g,hg,gi,gp⟩ := v
  obtain ⟨l,hl,li,lo,e⟩ := h.bernstein hf fi hg gi
  refine ⟨l,hl,li,lo,?_⟩
  intro i x ht
  rcases e _ ht with ef|eg
  · obtain ⟨y,hy⟩ := fp _ _ ht
    exact ⟨y,ef.symm.trans hy⟩
  · have hx := (hl.2 _ ht).1
    obtain ⟨j,y,ey⟩ := pb _ hx
    rw [ey] at hx eg
    obtain ⟨z,ez⟩ := gp j y hx
    obtain ⟨rfl,_⟩ := h.ordered_inj (eg.symm.trans ez)
    exact ⟨y,ey⟩

theorem Rows.classify (hr : Rows M k E) (h : ZF M) (hs : Family M k E S)
    (sel : Selection M S) : Classifiable M k E := by
  obtain ⟨s,ms,mem⟩ := sel
  intro i hi r row
  have sub (a) (ha : M.mem a r) := (hs a).mpr ⟨i,hi,(row a).mp ha⟩
  have relation : D2 M (M.atPair s) := fun C _ _ hx hy => Ctx.edge h (C.const _) hx hy
  obtain ⟨f,mf,ev⟩ := h.graph r (Cantor M) relation (by
    intro a ha
    exact ⟨_,(ms.2 _ (sub a ha)).1,(ms.2 _ (sub a ha)).2,
      fun _ _ e => (h.map_eval ms e).2.symm⟩)
  refine ⟨f,mf,?_⟩
  intro a b ha hb he
  have ea := (h.map_eval ms (ev _ ha)).2
  have eb := (h.map_eval ms (ev _ hb)).2
  have e := ea.trans (he.trans eb.symm)
  exact hr.unique h hi ((row _).mp ha) ((row _).mp hb) (mem _ (sub a ha))
    (e.symm ▸ mem _ (sub b hb))

theorem Rows.forward (hr : Rows M k E) (h : ZF M) (hs : Family M k E S)
    (sel : Selection M S) (hd : Tagged M k E P d) (hp : Product M k (Cantor M) p) :
    TaggedInj M d p := by
  obtain ⟨s,ms,mem⟩ := sel
  have ev (i a y) (ha : M.atPair d i a) (ey : M.atPair s a y) : M.mem y a := by
    obtain ⟨hi,ra,_⟩ := (hd.pair h).mp ha
    rw [← (h.map_eval ms ey).2]
    exact mem _ ((hs a).mpr ⟨i,hi,ra⟩)
  apply h.taggedInj d p hd.paired (R := fun _ => M.atPair s)
  · exact fun C _ _ _ _ hx hy => Ctx.edge h (C.const _) hx hy
  · intro i a ha
    obtain ⟨hi,ra,_⟩ := (hd.pair h).mp ha
    obtain ⟨hx,hy⟩ := ms.2 _ ((hs _).mpr ⟨i,hi,ra⟩)
    exact ⟨_,(hp.pair h).mpr ⟨hi,hx⟩,hy⟩
  · intro i a y z _ _ _ ey ez
    exact (h.map_eval ms ey).2.symm.trans (h.map_eval ms ez).2
  · intro i a b y ha hb _ ea eb
    obtain ⟨hi,ra,_⟩ := (hd.pair h).mp ha
    exact hr.unique h hi ra ((hd.pair h).mp hb).2.1 (ev _ _ _ ha ea) (ev _ _ _ hb eb)

/-- One embedding and a single simultaneous independence property. -/
def Independent (M : Sets.{u}) (k E P : M.obj) : Prop :=
  ∃ j, M.Map j (Cantor M) P ∧ M.InjOn j (Cantor M) ∧
    ∀ x y, M.mem x (Cantor M) → M.mem y (Cantor M) → x ≠ y →
      ∀ i, M.mem i k → ¬ M.atPair (M.app E i) (M.app j x) (M.app j y)

theorem Rows.backward (hr : Rows M k E) (h : ZF M) (sub : M.sub P (Cantor M))
    (ind : Independent M k E P) (hd : Tagged M k E P d)
    (hp : Product M k (Cantor M) p) : TaggedInj M p d := by
  obtain ⟨j,mj,_,apart⟩ := ind
  let R := fun (_ x a : M.obj) => ∃ z, M.atPair j x z ∧ M.mem z a
  have ev {i x a} (e : R i x a) : M.mem (M.app j x) a := by
    obtain ⟨z,hz,ha⟩ := e
    rw [(h.map_eval mj hz).2]
    exact ha
  apply h.taggedInj p d hp.paired (R := R)
  · intro C i x a _ hx ha
    unfold R
    apply Ctx.ex
    exact Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift hx) C.head)
      (Ctx.mem C.head (Ctx.lift ha))
  · intro i x hx
    obtain ⟨hi,hx⟩ := (hp.pair h).mp hx
    obtain ⟨hy,he⟩ := mj.2 x hx
    obtain ⟨a,ra,ha⟩ := hr.cover h hi (sub _ hy)
    exact ⟨a,(hd.pair h).mpr ⟨hi,ra,_,ha,hy⟩,_,he,ha⟩
  · intro i x a b hx ha hb ea eb
    exact hr.unique h ((hp.pair h).mp hx).1 ((hd.pair h).mp ha).2.1
      ((hd.pair h).mp hb).2.1 (ev (i := i) ea) (ev (i := i) eb)
  · intro i x y a hx hy ha ex ey
    obtain ⟨hi,ra,_⟩ := (hd.pair h).mp ha
    have eq := ((hr.member h hi ra (ev (i := i) ex) _).mp (ev (i := i) ey)).2
    exact Classical.byContradiction fun n =>
      apart x y ((hp.pair h).mp hx).2 ((hp.pair h).mp hy).2 n i hi eq

end IU621
