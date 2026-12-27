import IU611ActualPattern

/-! Actual pattern injection, its fixed parameter, and the simultaneous assignment on its full relatively definable domain. A missing point would exhibit a countable OD set with a non-OD member. -/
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

def PatternData (M : Sets.{u}) [ZF M] (c p s d f b u : M.obj) :=
  M.Map b s (M.power d) ∧ M.InjOn b s ∧
    (∀ x, M.mem x c → ∀ i, M.mem i d →
      (M.mem i (M.app b (M.app p x)) ↔ M.mem x (M.app f i))) ∧
    Ordinals M u ∧ RelativeOD M u u b

def CountableException (M : Sets.{u}) [ZF M] (s b u : M.obj) :=
  ∃ a t w x, M.mem a s ∧ TC M a t ∧ M.AtMost t M.omega ∧ Tag M u (M.app b a) w ∧
    Ordinals M w ∧ RelativeOD M w w a ∧ RelativeOD M w w t ∧
    M.mem x t ∧ ¬ RelativeOD M w w x

theorem PatternData.atRoot (k : PatternData M c p s d f b u) (o : M.Ordinal d)
    (ha : M.mem a s) (ht : TC M a t) :
    ∃ w, Tag M u (M.app b a) w ∧ Ordinals M w ∧ RelativeOD M w w a ∧
      RelativeOD M w w t ∧ ∀ x, RelativeOD M u (M.app b a) x ↔ RelativeOD M w w x :=
  rootTag k.2.2.2.1 o k.1 k.2.1 k.2.2.2.2 ha ht

theorem PatternData.assignment (k : PatternData M c p s d f b u) (o : M.Ordinal d)
    (hs : SubHC M s) :
    ∃ e, CoveredPart M s b u e ∧ Simultaneous M e ∧
      (e = s ∨ CountableException M s b u) := by
  obtain ⟨e,h⟩ := coveredPartExists s b u
  have hb := graph k.1
  refine ⟨_,h,coveredAssignment hb h,?_⟩
  by_cases l : CountableException M s b u
  · exact .inr l
  left
  apply z.ext
  intro a
  refine (h a).trans ⟨And.left,fun ha => ⟨ha,_,hb.2 _ ha,fun t ht x hx => ?_⟩⟩
  obtain ⟨_,m,n⟩ := hs a ha
  obtain rfl := tcUnique ht m
  obtain ⟨w,tag,ow,oa,ot,eq⟩ := k.atRoot o ha ht
  exact (eq x).mpr (Classical.byContradiction fun no =>
    l ⟨_,_,_,_,ha,ht,n,tag,ow,oa,ot,hx,no⟩)

theorem Kernel.patternData (ad : ADPlus M) (hc : Cantor M c)
    (k : Kernel M c p r) (m : M.Map p c s) (onto : M.Onto p c s) (hs : SubHC M s)
    (e : Separates M c r d f) (sm : RealImage M c d) :
    ∃ b u, PatternData M c p s d f b u := by
  obtain ⟨b,hb,inj,h⟩ := k.pattern m onto e
  obtain ⟨_,o,g⟩ := injectionOD ad hc hs e.1 sm hb
  exact ⟨_,_,hb,inj,h,o,g⟩

def Indistinguishable (M : Sets.{u}) [ZF M] (c r : M.obj) :=
  (¬ ∃ d f, Separates M c r d f) ∧
  (∃ u, Ordinals M u ∧ DescribesRelation M u c r ∧ RelativeOD M u u r) ∧
  ∀ u, Ordinals M u → ∃ x y, Twin M c r u x y

def PatternException (M : Sets.{u}) [ZF M] (c p r s : M.obj) :=
  ∃ d f b u, Separates M c r d f ∧ RealImage M c d ∧
    (∀ θ, IsTheta M c θ → M.mem d θ) ∧ PatternData M c p s d f b u ∧
    CountableException M s b u

theorem Kernel.obstructions (ad : ADPlus M) (hc : Cantor M c)
    (k : Kernel M c p r) (m : M.Map p c s) (onto : M.Onto p c s) (hs : SubHC M s)
    (bad : ¬ Simultaneous M s) :
    Indistinguishable M c r ∨ PatternException M c p r s := by
  by_cases h : ∃ d f, Separates M c r d f
  · obtain ⟨_,_,sep⟩ := h
    obtain ⟨_,_,e,sm⟩ := sep.shorten hc
    obtain ⟨_,_,g⟩ := k.patternData ad hc m onto hs e sm
    obtain ⟨_,_,assign,eq|ex⟩ := g.assignment e.1 hs
    · exact (bad (eq ▸ assign)).elim
    exact .inr ⟨_,_,_,_,e,sm,fun _ hθ => sm.belowTheta e.1 hθ,g,ex⟩
  refine .inl ⟨h,relationOD ad hc k.1,fun u _ => ?_⟩
  exact (invariantTests c r u).resolve_left (fun ⟨_,_,l,_⟩ => h ⟨_,_,l⟩)

end IU611.L
