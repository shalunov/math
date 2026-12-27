import IU611ParameterShift

/-! From a separating pattern to the root-closure graph. The graph is
formed before applying ordinal definability, so that projection uses a
single substitution in the same rank stage. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

variable {u : M.obj}

def ClosureGraph (M : Sets.{u}) (s b g : M.obj) :=
  ∀ p, M.mem p g ↔ ∃ a v t, M.mem a s ∧ M.atPair b a v ∧ TC M a t ∧ p = M.ordered v t

theorem closureGraphExists (hb : GraphOn M b s) : ∃ g, ClosureGraph M s b g := by
  let R := fun a p => ∃ v t, M.atPair b a v ∧ TC M a t ∧ p = M.ordered v t
  have tot (a) (ha : M.mem a s) : ∃ p, R a p ∧ ∀ w, R a w → w = p := by
    obtain ⟨_,k⟩ := tcExists a
    refine ⟨_,⟨_,_,hb.2 _ ha,k,rfl⟩,?_⟩
    rintro _ ⟨_,_,l,w,rfl⟩
    rw [(val hb l).2,tcUnique w k]
  obtain ⟨g,hg⟩ := replace s (R:=R) (by unfold R;repeat' first | apply D.tc | foStep) tot
  refine ⟨_,fun p => (hg p).trans ?_⟩
  constructor
  · rintro ⟨_,h,_,_,l,k,e⟩
    exact ⟨_,_,_,h,l,k,e⟩
  rintro ⟨_,_,_,h,l,k,e⟩
  exact ⟨_,h,_,_,l,k,e⟩

theorem ClosureGraph.at (h : ClosureGraph M s b g) (hb : GraphOn M b s)
    (inj : M.InjOn b s) (ha : M.mem a s) (ht : TC M a t) :
    ∀ y, M.atPair g (M.app b a) y ↔ y = t := by
  intro y
  constructor
  · intro hy
    obtain ⟨i,_,_,hi,l,k,e⟩ := (h _).mp hy
    obtain ⟨rfl,rfl⟩ := orderedEq.mp e
    obtain rfl := inj _ _ ha hi (val hb l).2
    exact tcUnique k ht
  rintro rfl
  exact (h _).mpr ⟨_,_,_,ha,hb.2 _ ha,ht,rfl⟩

theorem ClosureGraph.relative (h : ClosureGraph M s b g) (hb : GraphOn M b s)
    (inj : M.InjOn b s) (ha : M.mem a s) (ht : TC M a t) (od : RelativeOD M u u g) :
    RelativeOD M u (M.app b a) t :=
  od.lookup ((h.at hb inj ha ht _).mpr rfl) (fun _ => (h.at hb inj ha ht _).mp)

def ODDefect (M : Sets.{u}) [ZF M] (s b u : M.obj) :=
  ∃ a t x, M.mem a s ∧ Ordinals M (M.app b a) ∧ TC M a t ∧ M.AtMost t M.omega ∧
    RelativeOD M u (M.app b a) t ∧ M.mem x t ∧ ¬ RelativeOD M u (M.app b a) x

theorem odDefect (hs : SubHC M s) (o : M.Ordinal d)
    (hb : M.Map b s (M.power d)) (inj : M.InjOn b s) (h : ClosureGraph M s b g)
    (od : RelativeOD M u u g) (bad : ¬ Simultaneous M s) : ODDefect M s b u := by
  obtain ⟨a,t,x,ha,ht,hx,n⟩ := missingDefinition (graph hb) u bad
  obtain ⟨_,ht',k⟩ := hs a ha
  obtain rfl := tcUnique ht ht'
  have sub := (z.power_spec ..).mp (hb.2 _ ha).1
  exact ⟨_,_,_,ha,fun _ m => memberOrd o (sub _ m),ht,k,
    h.relative (graph hb) inj ha ht od,hx,n⟩

def FailureAtPattern (M : Sets.{u}) [ZF M] (c p s d f : M.obj) :=
  ∃ b g, M.Map b s (M.power d) ∧ M.InjOn b s ∧
    (∀ x, M.mem x c → ∀ i, M.mem i d →
      (M.mem i (M.app b (M.app p x)) ↔ M.mem x (M.app f i))) ∧ ClosureGraph M s b g ∧
      ((¬ ∃ u, Ordinals M u ∧ RelativeOD M u u g) ∨
        ∃ u, Ordinals M u ∧ RelativeOD M u u g ∧ ODDefect M s b u)

theorem Kernel.failureAtPattern (hr : Kernel M c p r) (hp : M.Map p c s)
    (onto : M.Onto p c s) (hs : SubHC M s) (bad : ¬ Simultaneous M s)
    (e : Separates M c r d f) : FailureAtPattern M c p s d f := by
  obtain ⟨b,hb,inj,lookup⟩ := hr.pattern hp onto e
  obtain ⟨g,hg⟩ := closureGraphExists (graph hb)
  refine ⟨_,_,hb,inj,lookup,hg,?_⟩
  by_cases k : ∃ u, Ordinals M u ∧ RelativeOD M u u g
  · obtain ⟨u,ou,hu⟩ := k
    exact .inr ⟨_,ou,hu,odDefect hs e.1 hb inj hg hu bad⟩
  exact .inl k

end IU611.L
