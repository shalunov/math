import IU611MartinChosenIndex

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

/- Apply the Martin comparison to local OD tests. Because both
orientations of a distinction are allowed, determinacy is used once
more to select which side is present on a cone. -/

variable {u : M.obj}

theorem checkAt (hf : GraphOn M f d) (m : M.atPair f j i)
    (k : Test M c r u j i a) (x : M.obj) :
    Included M c r u f x j ↔ M.mem x a := by
  constructor
  · rintro ⟨_,_,e,l,w⟩
    obtain rfl := (val hf e).2.trans (val hf m).2.symm
    exact l.unique k ▸ w
  exact fun w => ⟨_,_,m,k,w⟩

theorem splitOnCone (hd : Degrees M d) (k : Selector M c r u d x y f)
    (h : Large M (Available M c r u x y)) :
    Large M (fun j => ¬ (Included M c r u f x j ↔ Included M c r u f y j)) := by
  apply h.mp
  intro v hv
  have m := k.1.2 _ (hd.mem v)
  have l := (k.2 _ _ m).resolve_right (fun g => g.1 hv)
  obtain ⟨a,test,diff⟩ := l.1
  rw [checkAt k.1 m test,checkAt k.1 m test]
  exact diff

theorem differs (ad : AD M) (hd : Degrees M d) (k : Selector M c r u d x y f)
    (h : Large M (Available M c r u x y)) :
    ¬ (Recognized M c r u f x ↔ Recognized M c r u f y) := by
  intro same
  have l := splitOnCone hd k h
  rcases dichotomy (P:=Included M c r u f x) ad
      (by apply D.unary;apply includedD <;> repeat' foStep) with hx|hx
  · have hy := same.mp hx
    obtain ⟨_,no,p,q⟩ := (l.meet (hx.meet hy)).point
    exact no (iff_of_true p q)
  have hy : Recognized M c r u f y := by
    apply (l.meet hx).mp
    intro _ e
    exact Classical.byContradiction (fun n => e.1 (iff_of_false e.2 n))
  exact Large.exclusive (same.mpr hy) hx

def Aggregate (M : Sets.{u}) [ZF M] (c r u f b : M.obj) :=
  ∀ x, M.mem x b ↔ M.mem x c ∧ Recognized M c r u f x

theorem aggD {c r u f b : α → M.obj}
    (hc : E.V c) (hr : E.V r) (hu : E.V u) (hf : E.V f) (hb : E.V b) :
    D E (fun w => Aggregate M (c w) (r w) (u w) (f w) (b w)) := by
  unfold Aggregate
  repeat' first | apply recognizedD | foStep

theorem aggregateExists (c r u f : M.obj) : ∃ b, Aggregate M c r u f b :=
  separate c (P:=Recognized M c r u f) (by apply recognizedD <;> repeat' foStep)

theorem Aggregate.unique (hf : Rep M d f) (hg : Rep M d g) (e : Same M f g)
    (h : Aggregate M c r u f b) (k : Aggregate M c r u g v) : b = v := by
  apply z.ext
  intro x
  rw [h,k]
  exact and_congr Iff.rfl ⟨changeRep hf e,changeRep hg e.symm⟩

/-- The global list, formed without selecting a representative of any class. -/
theorem aggregateList (l : Family M d a) (idx : Index M a t g) (c r u : M.obj) :
    ∃ v, M.Map v t (M.power c) ∧
      ∀ f, M.mem f a → Aggregate M c r u f (M.app v (M.app g f)) := by
  let R := fun i b => ∃ f, M.atPair g f i ∧ Aggregate M c r u f b
  have defR : DefRel M R := by
    apply D.binary;unfold R;repeat' first | apply aggD | foStep
  have gen (i) (hi : M.mem i t) : ∃ b, M.mem b (M.power c) ∧ R i b := by
    obtain ⟨f,hf,rfl⟩ := idx.2.2.1 _ hi
    obtain ⟨b,hb⟩ := aggregateExists c r u f
    exact ⟨_,(z.power_spec ..).mpr (fun _ p => ((hb _).mp p).1),_,(idx.2.1.2 _ hf).2,hb⟩
  have un (i b v) (p : R i b) (q : R i v) : b = v := by
    obtain ⟨f,hf,w⟩ := p
    obtain ⟨h,hh,y⟩ := q
    obtain ⟨m,rfl⟩ := val (graph idx.2.1) hf
    obtain ⟨n,e⟩ := val (graph idx.2.1) hh
    exact w.unique (l _ m) (l _ n) ((idx.2.2.2 _ _ m n).1.mp e) y
  obtain ⟨v,mv,k⟩ := makeGraph defR gen (fun _ _ _ _ _ _ => un _ _ _)
  refine ⟨_,mv,fun f hf => ?_⟩
  obtain ⟨b,hb⟩ := aggregateExists c r u f
  have eq := un _ _ _ (k _ (idx.2.1.2 _ hf).1) ⟨_,(idx.2.1.2 _ hf).2,hb⟩
  rw [eq]
  exact hb

def LocalSuccess (M : Sets.{u}) [ZF M] (c r u : M.obj) :=
  ∀ x y, M.mem x c → M.mem y c → ¬ M.atPair r x y → Large M (Available M c r u x y)

theorem selectedSeparates (ad : AD M) (hc : Cantor M c) (hd : Degrees M d)
    (k : Selected M c r u d a) (idx : Index M a t g) (ok : LocalSuccess M c r u) :
    ∃ v, Separates M c r t v := by
  obtain ⟨v,m,agg⟩ := aggregateList k.family idx c r u
  have hit (f x) (hf : M.mem f a) (hx : M.mem x c) :
      M.mem x (M.app v (M.app g f)) ↔ Recognized M c r u f x :=
    (agg f hf x).trans (and_iff_right hx)
  refine ⟨_,idx.1,m,?_,?_⟩
  · intro i hi empty
    obtain ⟨f,hf,rfl⟩ := idx.2.2.1 _ hi
    obtain ⟨x,y,hx,hy,n,h⟩ := (k _).mp hf
    apply differs ad hd h (ok _ _ hx hy n)
    rw [← hit f x hf hx,← hit f y hf hy,empty]
    exact iff_of_false (z.empty_spec _) (z.empty_spec _)
  intro x y hx hy
  constructor
  · intro e i hi
    obtain ⟨f,hf,rfl⟩ := idx.2.2.1 _ hi
    rw [hit _ _ hf hx,hit _ _ hf hy]
    exact invariant hc hx hy e u f
  intro eq
  apply Classical.byContradiction
  intro ne
  obtain ⟨f,s⟩ := selectorExists c r u d x y
  have hf := (k _).mpr ⟨_,_,hx,hy,ne,s⟩
  have w := eq _ (idx.2.1.2 _ hf).1
  rw [hit _ _ hf hx,hit _ _ hf hy] at w
  exact differs ad hd s (ok x y hx hy ne) w

end IU611.Martin
