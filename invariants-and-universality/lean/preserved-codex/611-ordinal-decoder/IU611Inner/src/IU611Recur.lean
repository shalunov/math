import IU611Describe

/-! Definable transfinite recursion on the internal ordinals. Only
internal partial functions occur in the compatibility argument. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}

theorem graphExt (hf : GraphOn M f a) (hg : GraphOn M g a)
    (h : ∀ i, M.mem i a → M.app f i = M.app g i) : f = g := by
  apply z.ext
  intro u
  constructor
  · intro hu
    obtain ⟨i,hi,rfl⟩ := hf.1 _ hu
    rw [h i hi]
    exact hg.2 i hi
  intro hu
  obtain ⟨i,hi,rfl⟩ := hg.1 _ hu
  rw [←h i hi]
  exact hf.2 i hi

theorem restrictFn (hf : GraphOn M f a) (sub : M.sub b a) :
    ∃ g, GraphOn M g b ∧ M.sub g f := by
  have h (i) (hi : M.mem i b) : ∃ t, M.atPair f i t ∧ ∀ v, M.atPair f i v → v = t :=
    ⟨_,hf.2 _ (sub _ hi),fun _ e => (val hf e).2⟩
  obtain ⟨g,hg,k⟩ := buildGraph b (R := fun i t => M.atPair f i t) (by fo) h
  refine ⟨_,hg,fun u hu => ?_⟩
  obtain ⟨i,hi,rfl⟩ := hg.1 _ hu
  exact k _ hi

theorem restricted (hf : GraphOn M f a) (hg : GraphOn M g b)
    (sub : M.sub g f) (hi : M.mem i b) : M.app g i = M.app f i :=
  (val hf (sub _ (hg.2 i hi) : M.atPair f i (M.app g i))).2

structure Rule (M : Sets.{u}) where
  law : M.obj → M.obj → M.obj → Prop
  describe : ∀ {α : Type u} {E : Context M α} {a b c : α → M.obj},
    E.V a → E.V b → E.V c → D E (fun x => law (a x) (b x) (c x))
  yield : ∀ i f, M.Ordinal i → GraphOn M f i →
    ∃ t, law i f t ∧ ∀ y, law i f y → y = t

namespace Rule
variable (R : Rule M)

def Run (a f : M.obj) := GraphOn M f a ∧
  ∀ i, M.mem i a → ∃ g t, GraphOn M g i ∧ M.sub g f ∧ M.atPair f i t ∧ R.law i g t

def Value (a t : M.obj) := ∃ f, R.Run a f ∧ R.law a f t

theorem runD {E : Context M α} {a f : α → M.obj} (ha : E.V a) (hf : E.V f) :
    D E (fun x => R.Run (a x) (f x)) := by
  unfold Run
  repeat' first | apply R.describe | foStep

theorem valueD {E : Context M α} {a t : α → M.obj} (ha : E.V a) (ht : E.V t) :
    D E (fun x => R.Value (a x) (t x)) := by
  unfold Value
  repeat' first | apply R.runD | apply R.describe | foStep

theorem runRestrict (hf : R.Run a f) (sub : M.sub b a)
    (hb : M.Ordinal b) (hg : GraphOn M g b) (hs : M.sub g f) : R.Run b g := by
  refine ⟨hg,fun i hi => ?_⟩
  obtain ⟨k,t,hk,hks,ht,h⟩ := hf.2 i (sub _ hi)
  have eq := (val hf.1 ht).2.trans (restricted hf.1 hg hs hi).symm
  subst t
  refine ⟨k,_,hk,?_,hg.2 _ hi,h⟩
  intro u hu
  obtain ⟨j,hj,rfl⟩ := hk.1 u hu
  have hj' := hb.1 _ hi _ hj
  rw [restricted hf.1 hk hks hj,←restricted hf.1 hg hs hj']
  exact hg.2 j hj'

theorem compatible (ha : M.Ordinal a) (hf : R.Run a f) (hg : R.Run a g) : f = g := by
  apply graphExt hf.1 hg.1
  intro i hi
  apply Classical.byContradiction
  intro ne
  let P := fun j => ∃ x y, M.atPair f j x ∧ M.atPair g j y ∧ x ≠ y
  have dp : DefPred M P := by apply D.unary;unfold P;fo
  obtain ⟨j,hj,⟨x,y,hx,hy,k⟩,min⟩ := minimal dp hi
    ⟨_,_,hf.1.2 _ hi,hg.1.2 _ hi,ne⟩
  obtain ⟨u,z₁,hu,huf,h₁,q₁⟩ := hf.2 _ hj
  obtain ⟨v,z₂,hv,hvg,h₂,q₂⟩ := hg.2 _ hj
  have eq : u = v := by
    apply graphExt hu hv
    intro l hl
    exact Classical.byContradiction (fun h => min l (ha.1 _ hj _ hl) hl
      ⟨_,_,huf _ (hu.2 _ hl),hvg _ (hv.2 _ hl),h⟩)
  subst v
  obtain ⟨_,_,uniq⟩ := R.yield _ _ (memberOrd ha hj) hu
  apply k
  exact ((val hf.1 hx).2.trans (val hf.1 h₁).2.symm).trans
    (((uniq _ q₁).trans (uniq _ q₂).symm).trans
      ((val hg.1 h₂).2.trans (val hg.1 hy).2.symm))

theorem unique (ha : M.Ordinal a) (h : R.Value a x) (k : R.Value a y) : x = y := by
  obtain ⟨f,hf,hx⟩ := h
  obtain ⟨g,hg,hy⟩ := k
  have eq := R.compatible ha hf hg
  subst g
  obtain ⟨_,_,u⟩ := R.yield a f ha hf.1
  exact (u _ hx).trans (u _ hy).symm

theorem past (ha : M.Ordinal a) (hf : R.Run a f) (hi : M.mem i a) :
    R.Value i (M.app f i) := by
  obtain ⟨g,t,hg,sub,ht,h⟩ := hf.2 i hi
  rw [← (val hf.1 ht).2]
  exact ⟨g,R.runRestrict hf (ha.1 _ hi) (memberOrd ha hi) hg sub,h⟩

theorem assemble (ha : M.Ordinal a) (h : ∀ i, M.mem i a → ∃ f, R.Run i f) :
    ∃ f, R.Run a f := by
  have total (i) (hi : M.mem i a) : ∃ t, R.Value i t ∧ ∀ y, R.Value i y → y = t := by
    obtain ⟨f,hf⟩ := h i hi
    obtain ⟨t,ht,_⟩ := R.yield i f (memberOrd ha hi) hf.1
    have k : R.Value i t := ⟨f,hf,ht⟩
    exact ⟨t,k,fun _ hy => R.unique (memberOrd ha hi) hy k⟩
  obtain ⟨g,hg,k⟩ := buildGraph (R := R.Value) a (R.valueD (there root) here) total
  refine ⟨g,hg,fun i hi => ?_⟩
  obtain ⟨u,hu,he⟩ := k i hi
  refine ⟨u,_,hu.1,?_,hg.2 _ hi,he⟩
  intro t ht
  obtain ⟨j,hj,rfl⟩ := hu.1.1 _ ht
  have hj' := ha.1 _ hi _ hj
  rw [R.unique (memberOrd ha hj') (R.past (memberOrd ha hi) hu hj) (k j hj')]
  exact hg.2 _ hj'

theorem existsRun (ha : M.Ordinal a) : ∃ f, R.Run a f := by
  apply Classical.byContradiction
  intro bad
  have d : D (Context.base M) (fun x => ¬ ∃ f, R.Run x f) := by
    apply D.not; apply D.ex; exact R.runD (there root) here
  obtain ⟨x,hx,hbad,min⟩ := leastOrd d ⟨a,ha,bad⟩
  exact hbad (R.assemble hx (fun i hi => Classical.byContradiction (min i hi)))

theorem total (ha : M.Ordinal a) : ∃ t, R.Value a t := by
  obtain ⟨f,hf⟩ := R.existsRun ha
  obtain ⟨t,ht,_⟩ := R.yield a f ha hf.1
  exact ⟨t,f,hf,ht⟩

end Rule
end IU611.L
