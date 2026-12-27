import IU611MartinChoice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

/- The equivalence classes are sets of actual functions in the entire
specified product. Restriction will be on the set of classes only. -/

def ClassOf (M : Sets.{u}) [ZF M] (p f x : M.obj) :=
  ∀ g, M.mem g x ↔ M.mem g p ∧ Same M f g

def Projection (M : Sets.{u}) [ZF M] (p q s : M.obj) :=
  M.Map s p q ∧ M.Onto s p q ∧ ∀ f, M.mem f p → ClassOf M p f (M.app s f)

def Earlier (M : Sets.{u}) [ZF M] (x y : M.obj) :=
  ∃ f g, M.mem f x ∧ M.mem g y ∧ Below M f g

def OrderOn (M : Sets.{u}) [ZF M] (q r : M.obj) :=
  Square M r q ∧ ∀ x y, M.mem x q → M.mem y q → (M.atPair r x y ↔ Earlier M x y)

theorem classExists (p f : M.obj) : ∃ x, ClassOf M p f x :=
  separate p (P:=Same M f) (by apply sameD <;> repeat' foStep)

theorem project (p : M.obj) : ∃ q s r, Projection M p q s ∧ OrderOn M q r := by
  have tot (f) (_ : M.mem f p) : ∃ x, ClassOf M p f x ∧ ∀ y, ClassOf M p f y → y = x := by
    obtain ⟨x,hx⟩ := classExists p f
    exact ⟨_,hx,fun _ hy => z.ext _ _ (fun i => (hy i).trans (hx i).symm)⟩
  obtain ⟨s,m,k⟩ := buildGraph p (R:=ClassOf M p)
    (by unfold ClassOf;repeat' first | apply sameD | foStep) tot
  obtain ⟨q,hq⟩ := rangeExists m
  obtain ⟨r,sq,rel⟩ := binarySet q (P:=Earlier M)
    (by apply D.binary;unfold Earlier;repeat' first | apply belowD | foStep)
  refine ⟨_,_,_,⟨⟨m.1,fun f h => ⟨(hq _).mpr ⟨_,h,m.2 _ h⟩,m.2 _ h⟩⟩,?_,k⟩,sq,rel⟩
  intro x hx
  obtain ⟨f,hf,e⟩ := (hq x).mp hx
  exact ⟨_,hf,(val m e).2.symm⟩

theorem Projection.eq (hd : Degrees M d) (hp : Family M d p)
    (h : Projection M p q s) (hf : M.mem f p) (hg : M.mem g p) :
    M.app s f = M.app s g ↔ Same M f g := by
  constructor
  · intro e
    have m := (h.2.2 g hg g).mpr ⟨hg,Same.refl hd (hp _ hg)⟩
    rw [← e] at m
    exact ((h.2.2 f hf g).mp m).2
  intro l
  apply z.ext
  intro i
  rw [h.2.2 _ hf,h.2.2 _ hg]
  exact and_congr Iff.rfl ⟨Same.trans (hp _ hf) l.symm,Same.trans (hp _ hg) l⟩

theorem Projection.lt (hd : Degrees M d) (hp : Family M d p)
    (h : Projection M p q s) (k : OrderOn M q r) (hf : M.mem f p) (hg : M.mem g p) :
    M.atPair r (M.app s f) (M.app s g) ↔ Below M f g := by
  rw [k.2 _ _ (h.1.2 _ hf).1 (h.1.2 _ hg).1]
  constructor
  · rintro ⟨u,v,a,b,l⟩
    obtain ⟨hu,e⟩ := (h.2.2 _ hf _).mp a
    obtain ⟨hv,w⟩ := (h.2.2 _ hg _).mp b
    exact l.swap (hp _ hu) (hp _ hv) e.symm w.symm
  intro l
  exact ⟨_,_,(h.2.2 _ hf _).mpr ⟨hf,Same.refl hd (hp _ hf)⟩,
    (h.2.2 _ hg _).mpr ⟨hg,Same.refl hd (hp _ hg)⟩,l⟩

def StrictTotal (M : Sets.{u}) (q r : M.obj) :=
  (∀ x, M.mem x q → ¬ M.atPair r x x) ∧
  (∀ x y t, M.mem x q → M.mem y q → M.mem t q →
    M.atPair r x y → M.atPair r y t → M.atPair r x t) ∧
  ∀ x y, M.mem x q → M.mem y q → x = y ∨ M.atPair r x y ∨ M.atPair r y x

theorem linear (ad : AD M) (hd : Degrees M d) (hp : Family M d p)
    (h : Projection M p q s) (k : OrderOn M q r) : StrictTotal M q r := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨_,u,rfl⟩ := h.2.1 _ hx
    exact fun e => belowIrrefl hd (hp _ u) ((h.lt hd hp k u u).mp e)
  · intro x y w hx hy hw
    obtain ⟨_,u,rfl⟩ := h.2.1 _ hx
    obtain ⟨_,v,rfl⟩ := h.2.1 _ hy
    obtain ⟨_,l,rfl⟩ := h.2.1 _ hw
    rw [h.lt hd hp k u v,h.lt hd hp k v l,h.lt hd hp k u l]
    exact Below.trans hd (hp _ u) (hp _ v) (hp _ l)
  intro x y hx hy
  obtain ⟨_,u,rfl⟩ := h.2.1 _ hx
  obtain ⟨_,v,rfl⟩ := h.2.1 _ hy
  rw [h.eq hd hp u v,h.lt hd hp k u v,h.lt hd hp k v u]
  exact compare ad hd (hp _ u) (hp _ v)

def Reached (M : Sets.{u}) (s a b : M.obj) :=
  ∀ x, M.mem x b ↔ ∃ f, M.mem f a ∧ M.atPair s f x

theorem reachedExists (hs : GraphOn M s p) (sub : M.sub a p) : ∃ b, Reached M s a b :=
  replace a (R:=fun f x => M.atPair s f x) (by repeat' foStep)
    (fun f h => ⟨_,hs.2 _ (sub _ h),fun _ u => (val hs u).2⟩)

theorem Reached.sub (h : Reached M s a b) (hs : M.Map s p q) : M.sub b q := by
  intro x hx
  obtain ⟨_,_,l⟩ := (h _).mp hx
  rw [(val (graph hs) l).2]
  exact (hs.2 _ (val (graph hs) l).1).1

theorem reachedWF (ad : AD M) (dc : DCR M) (hc : Cantor M c)
    (hd : Degrees M d) (hp : Family M d p) (h : Projection M p q s)
    (k : OrderOn M q r) (sub : M.sub a p) (small : RealImage M c a)
    (hit : Reached M s a b) : WF M b r := by
  intro t ht ne
  obtain ⟨u,hu⟩ := separate a (P:=fun f => ∃ x, M.atPair s f x ∧ M.mem x t)
    (by repeat' foStep)
  have us : M.sub u a := fun _ e => ((hu _).mp e).1
  have onto (x) (hx : M.mem x t) : ∃ f, M.mem f u ∧ M.app s f = x := by
    obtain ⟨_,m,l⟩ := (hit _).mp (ht _ hx)
    exact ⟨_,(hu _).mpr ⟨m,_,l,hx⟩,(val (graph h.1) l).2.symm⟩
  obtain ⟨_,hx,_⟩ := z.foundation _ ne
  obtain ⟨_,hf,_⟩ := onto _ hx
  have un : u ≠ M.empty := fun e => z.empty_spec _ (e ▸ hf)
  obtain ⟨f,m,low⟩ := minimumOfRealImage ad dc hc hd
    ((hp.sub sub).sub us) (small.sub us) un
  obtain ⟨_,_,l,v⟩ := (hu _).mp m
  rw [(val (graph h.1) l).2] at v
  refine ⟨_,v,fun x hx' e => ?_⟩
  obtain ⟨_,w,rfl⟩ := onto _ hx'
  exact low _ w ((h.lt hd hp k (sub _ (us _ w)) (sub _ (us _ m))).mp e)

end IU611.Martin
