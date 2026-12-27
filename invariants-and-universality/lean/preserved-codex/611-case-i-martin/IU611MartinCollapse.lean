import IU611MartinClasses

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

/- Collapse on precisely the reached classes. The represented functions
need not inject into C and there is no choice of representatives. -/

theorem orderCollapse (h : WellOrder M r b) :
    ∃ t g, M.Ordinal t ∧ M.Map g b t ∧ M.InjOn g b ∧ M.Onto g b t ∧
      ∀ x y, M.mem x b → M.mem y b →
        (M.atPair r x y ↔ M.mem (M.app g x) (M.app g y)) := by
  obtain ⟨g,hg⟩ := foldExists (show WF M b r from h.2.2.2.2)
  obtain ⟨t,ht⟩ := rangeExists hg.1
  have mg : M.Map g b t :=
    ⟨hg.1.1,fun x hx => ⟨(ht _).mpr ⟨_,hx,hg.1.2 _ hx⟩,hg.1.2 _ hx⟩⟩
  have onto : M.Onto g b t := by
    intro y hy
    obtain ⟨_,hi,u⟩ := (ht _).mp hy
    exact ⟨_,hi,(val hg.1 u).2.symm⟩
  have inc (i j) (hi : M.mem i b) (hj : M.mem j b) (l : M.atPair r i j) :
      M.mem (M.app g i) (M.app g j) := (hg.step hj _).mpr ⟨_,hi,l,rfl⟩
  have inj : M.InjOn g b := by
    intro i j hi hj e
    refine (h.2.2.2.1 i j hi hj).resolve_right ?_
    rintro (l|l)
    · have m := inc _ _ hi hj l;rw [e] at m;exact irreflexive _ m
    have m := inc _ _ hj hi l;rw [e] at m;exact irreflexive _ m
  refine ⟨_,_,⟨hg.trans ht,?_,?_⟩,mg,inj,onto,?_⟩
  · intro x hx
    obtain ⟨_,hi,rfl⟩ := onto _ hx
    intro y hy z hz
    obtain ⟨_,hj,ji,rfl⟩ := (hg.step hi _).mp hy
    obtain ⟨_,hk,kj,rfl⟩ := (hg.step hj _).mp hz
    exact inc _ _ hk hi (h.2.2.1 _ _ _ hk hj hi kj ji)
  · intro x y hx hy
    obtain ⟨_,hi,rfl⟩ := onto _ hx
    obtain ⟨_,hj,rfl⟩ := onto _ hy
    exact (h.2.2.2.1 _ _ hi hj).imp (congrArg (M.app g))
      (Or.imp (inc _ _ hi hj) (inc _ _ hj hi))
  intro i j hi hj
  refine ⟨inc _ _ hi hj,fun e => ?_⟩
  obtain ⟨_,hk,l,v⟩ := (hg.step hj _).mp e
  obtain rfl := inj _ _ hi hk v
  exact l

theorem restrictOrder (h : StrictTotal M q r) (sub : M.sub b q) (wf : WF M b r) :
    ∃ e, WellOrder M e b ∧ ∀ x y, M.mem x b → M.mem y b →
      (M.atPair e x y ↔ M.atPair r x y) := by
  obtain ⟨e,sq,k⟩ := binarySet b (P:=M.atPair r) (by apply D.binary;repeat' foStep)
  refine ⟨_,⟨sq,?_,?_,?_,?_⟩,k⟩
  · exact fun _ u v => h.1 _ (sub _ u) ((k _ _ u u).mp v)
  · exact fun _ _ _ i j l u v => (k _ _ i l).mpr
      (h.2.1 _ _ _ (sub _ i) (sub _ j) (sub _ l) ((k _ _ i j).mp u) ((k _ _ j l).mp v))
  · intro x y i j
    rw [k _ _ i j,k _ _ j i]
    exact h.2.2 _ _ (sub _ i) (sub _ j)
  intro a ha ne
  obtain ⟨x,hx,l⟩ := wf a ha ne
  exact ⟨_,hx,fun _ u v => l _ u ((k _ _ (ha _ u) (ha _ hx)).mp v)⟩

/-- Exactly the ordinal-valued graph on the supplied representatives.
Equal indices are equivalent to equality on a cone, in both directions. -/
def Index (M : Sets.{u}) [ZF M] (a t g : M.obj) :=
  M.Ordinal t ∧ M.Map g a t ∧ M.Onto g a t ∧
    ∀ f h, M.mem f a → M.mem h a →
      (M.app g f = M.app g h ↔ Same M f h) ∧
      (M.mem (M.app g f) (M.app g h) ↔ Below M f h)

def ClassIndex (M : Sets.{u}) [ZF M] (p a t g : M.obj) :=
  ∃ q s r b e k, Projection M p q s ∧ OrderOn M q r ∧ StrictTotal M q r ∧
    Reached M s a b ∧ WellOrder M e b ∧
    (∀ x y, M.mem x b → M.mem y b → (M.atPair e x y ↔ M.atPair r x y)) ∧
    M.Map k b t ∧ M.InjOn k b ∧ M.Onto k b t ∧
    (∀ x y, M.mem x b → M.mem y b →
      (M.atPair e x y ↔ M.mem (M.app k x) (M.app k y))) ∧
    (∀ f, M.mem f a → M.app g f = M.app k (M.app s f)) ∧ Index M a t g

theorem representedQuotient (ad : AD M) (dc : DCR M) (hc : Cantor M c)
    (hd : Degrees M d) (hp : Family M d p) (sub : M.sub a p) (small : RealImage M c a) :
    ∃ t g, ClassIndex M p a t g := by
  obtain ⟨q,s,r,h,k⟩ := project p
  obtain ⟨b,hit⟩ := reachedExists (graph h.1) sub
  have l := linear ad hd hp h k
  have wf := reachedWF ad dc hc hd hp h k sub small hit
  obtain ⟨e,wo,eq⟩ := restrictOrder l (hit.sub h.1) wf
  obtain ⟨t,u,ot,mu,inj,onto,ord⟩ := orderCollapse wo
  have mem (x) (hx : M.mem x a) : M.mem (M.app s x) b :=
    (hit _).mpr ⟨_,hx,(h.1.2 _ (sub _ hx)).2⟩
  obtain ⟨v,mv,le⟩ := restrictFn (graph h.1) sub
  have vv (x) (hx : M.mem x a) := restricted (graph h.1) mv le hx
  have m : M.Map v a b := ⟨mv.1,fun x hx => ⟨by rw [vv _ hx];exact mem _ hx,mv.2 _ hx⟩⟩
  obtain ⟨g,mg,vg⟩ := compose m mu
  have formula (x) (hx : M.mem x a) : M.app g x = M.app u (M.app s x) := by
    rw [vg _ hx,vv _ hx]
  refine ⟨_,_,_,_,_,_,_,_,h,k,l,hit,wo,eq,mu,inj,onto,ord,formula,ot,mg,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := onto _ hy
    obtain ⟨f,hf,pf⟩ := (hit _).mp hx
    exact ⟨_,hf,by rw [formula _ hf,(val (graph h.1) pf).2]⟩
  intro x y hx hy
  rw [formula _ hx,formula _ hy,← ord _ _ (mem _ hx) (mem _ hy),
    eq _ _ (mem _ hx) (mem _ hy),h.lt hd hp k (sub _ hx) (sub _ hy),
    ← h.eq hd hp (sub _ hx) (sub _ hy)]
  exact ⟨⟨inj _ _ (mem _ hx) (mem _ hy),congrArg _⟩,Iff.rfl⟩

end IU611.Martin
