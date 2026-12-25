import IUPrinted15127ActualD8ExactElevenMaskHornPositiveArm
import JointGroupsOneIntervalExact

/-! Actual native pair/triple tests for carrying the one-interval
obstruction into the printed single-Horn subclass. A triple retains
the two actual existential product masks, so it is preserved by every
injective group homomorphism. The control U is a W-role mask, not a
quantified predicate about ambient controls. -/

namespace InvariantsUniversality.OneHornD8

universe u

variable {G H : Type u} [Group G] [Group H]

abbrev OriginalMask (G : Type u) := G×G

def maskGuard (refs : G×G) (X : OriginalMask G) : Prop :=
  commutator X.1 refs.1=1 ∧ commutator X.2 refs.2=1 ∧
    commutator X.1 refs.2=commutator refs.1 X.2

def maskE (refs : G×G) (X : OriginalMask G) : G := commutator X.1 refs.2
def maskM (X Y : OriginalMask G) : G := commutator X.1 Y.2

/-- Ref slots a,b and the nine carried mask pairs
P,Q,Z,Z′,W,U,u,v,t in that order. D,D′ are triple witnesses. -/
structure IntervalMaskPacket (G : Type u) where
  refs : G×G
  slots : Fin 9 → OriginalMask G

namespace IntervalMaskPacket

def guarded (p : IntervalMaskPacket G) : Prop :=
  ∀ i,maskGuard p.refs (p.slots i)

def phiFalse (a b : IntervalMaskPacket G) : Prop :=
  a.refs=b.refs ∧ a.guarded ∧ b.guarded ∧
    maskM (a.slots 0) (b.slots 6)=maskE a.refs (a.slots 2)

def phiTrue (b c : IntervalMaskPacket G) : Prop :=
  b.refs=c.refs ∧ b.guarded ∧ c.guarded ∧
    maskM (c.slots 1) (b.slots 7)=maskE c.refs (c.slots 3) ∧
    maskM (b.slots 6) (c.slots 4)=maskM (b.slots 7) (c.slots 4) ∧
    maskM (b.slots 7) (c.slots 4)=maskM (c.slots 5) (b.slots 8)

def phi : Bool → IntervalMaskPacket G → IntervalMaskPacket G → Prop
  | false => phiFalse
  | true => phiTrue

def psiBody (a c d : IntervalMaskPacket G) (D D' : OriginalMask G) : Prop :=
  maskGuard a.refs D ∧ maskGuard a.refs D' ∧
    maskM (a.slots 0) (d.slots 5)=maskM (c.slots 1) (d.slots 5) ∧
    maskM (a.slots 2) (d.slots 4)=maskE a.refs D ∧
    maskM (c.slots 3) (d.slots 4)=maskE a.refs D' ∧
    maskE a.refs D≠maskE a.refs D'

def psi (a c d : IntervalMaskPacket G) : Prop :=
  a.refs=c.refs ∧ a.refs=d.refs ∧ a.guarded ∧ c.guarded ∧ d.guarded ∧
    ∃ D D' : OriginalMask G,psiBody a c d D D'

private def roleLane (a b c d : IntervalMaskPacket G) (D D' : OriginalMask G) :
    Mask→OriginalMask G
  | .P => a.slots 0
  | .Q => c.slots 1
  | .Z => a.slots 2
  | .Zprime => c.slots 3
  | .W => d.slots 4
  | .U => d.slots 5
  | .u => b.slots 6
  | .v => b.slots 7
  | .t => b.slots 8
  | .D => D
  | .Dprime => D'

theorem original_horn_yields_actual_interval_exclusion
    (hHorn : ∀ F : OriginalMaskFrame G,F.Antecedent → F.Conclusion) :
    IU.Root.Ch17.JointGroups.IntervalExclusion
      (phi (G:=G)) (psi (G:=G)) := by
  intro a b c d h₀ h₁ h₂ h₃
  obtain ⟨hab,ha,hb,hPu⟩ := h₀
  obtain ⟨_,_,_,hQv,_,_⟩ := h₁
  obtain ⟨_,_,_,_,huW,hvW⟩ := h₂
  obtain ⟨hac,had,_,hc,hd,D,D',hD,hD',hPQ,hZW,hZ'W,hDifferent⟩ := h₃
  let roles := roleLane a b c d D D'
  let F : OriginalMaskFrame G :=
    {a:=a.refs.1,b:=a.refs.2,x:=fun i=>(roles i).1,y:=fun i=>(roles i).2}
  have gb (i : Fin 9) : maskGuard a.refs (b.slots i) := by rw [hab]; exact hb i
  have gc (i : Fin 9) : maskGuard a.refs (c.slots i) := by rw [hac]; exact hc i
  have gd (i : Fin 9) : maskGuard a.refs (d.slots i) := by rw [had]; exact hd i
  have hGuards : F.Guards := by
    intro i
    cases i with
    | P => exact ha 0
    | Q => exact gc 1
    | Z => exact ha 2
    | Zprime => exact gc 3
    | W => exact gd 4
    | U => exact gd 5
    | u => exact gb 6
    | v => exact gb 7
    | t => exact gb 8
    | D => exact hD
    | Dprime => exact hD'
  have hQv' : F.m .Q .v=F.e .Zprime := by
    change maskM (c.slots 1) (b.slots 7)=maskE a.refs (c.slots 3)
    rw [hac]
    exact hQv
  exact hDifferent (hHorn F ⟨hGuards,hPu,hQv',huW,hvW,hPQ,hZW,hZ'W⟩)

def mapMask (f : G→*H) (X : OriginalMask G) : OriginalMask H := (f X.1,f X.2)

def mapPacket (f : G→*H) (p : IntervalMaskPacket G) : IntervalMaskPacket H :=
  ⟨mapMask f p.refs,fun i=>mapMask f (p.slots i)⟩

private theorem mapMask_guard (f : G→*H) {refs X : OriginalMask G}
    (h : maskGuard refs X) : maskGuard (mapMask f refs) (mapMask f X) := by
  have hcomm (a b : G) : commutator (f a) (f b)=f (commutator a b) := by simp [commutator]
  change commutator (f X.1) (f refs.1)=1 ∧ commutator (f X.2) (f refs.2)=1 ∧
    commutator (f X.1) (f refs.2)=commutator (f refs.1) (f X.2)
  exact ⟨by simpa only [hcomm,map_one] using congrArg f h.1,
    by simpa only [hcomm,map_one] using congrArg f h.2.1,
    by simpa only [hcomm] using congrArg f h.2.2⟩

private theorem mapPacket_guarded (f : G→*H) {p : IntervalMaskPacket G}
    (hp : p.guarded) : (mapPacket f p).guarded :=
  fun i=>mapMask_guard f (hp i)

private theorem mapMask_m (f : G→*H) (X Y : OriginalMask G) :
    maskM (mapMask f X) (mapMask f Y)=f (maskM X Y) := by
  simp [maskM,mapMask,commutator]

private theorem mapMask_e (f : G→*H) (refs X : OriginalMask G) :
    maskE (mapMask f refs) (mapMask f X)=f (maskE refs X) := by
  simp [maskE,mapMask,commutator]

theorem intervalPhi_preserved (f : G→*H) (bit : Bool) {p q : IntervalMaskPacket G}
    (h : phi bit p q) : phi bit (mapPacket f p) (mapPacket f q) := by
  cases bit with
  | false =>
    obtain ⟨hr,hp,hq,hEq⟩ := h
    refine ⟨congrArg (mapMask f) hr,mapPacket_guarded f hp,mapPacket_guarded f hq,?_⟩
    simpa only [mapPacket,mapMask_m,mapMask_e] using congrArg f hEq
  | true =>
    obtain ⟨hr,hp,hq,hEq,hl,hr'⟩ := h
    refine ⟨congrArg (mapMask f) hr,mapPacket_guarded f hp,mapPacket_guarded f hq,?_,?_,?_⟩
    · simpa only [mapPacket,mapMask_m,mapMask_e] using congrArg f hEq
    · simpa only [mapPacket,mapMask_m] using congrArg f hl
    · simpa only [mapPacket,mapMask_m] using congrArg f hr'

theorem intervalPsi_preserved (f : G→*H) (hf : Function.Injective f)
    {a c d : IntervalMaskPacket G} (h : psi a c d) :
    psi (mapPacket f a) (mapPacket f c) (mapPacket f d) := by
  obtain ⟨hac,had,ha,hc,hd,D,D',hD,hD',hEq,hl,hr,hNe⟩ := h
  refine ⟨congrArg (mapMask f) hac,congrArg (mapMask f) had,
    mapPacket_guarded f ha,mapPacket_guarded f hc,mapPacket_guarded f hd,
    mapMask f D,mapMask f D',mapMask_guard f hD,mapMask_guard f hD',?_,?_,?_,?_⟩
  · simpa only [mapPacket,mapMask_m] using congrArg f hEq
  · simpa only [mapPacket,mapMask_m,mapMask_e] using congrArg f hl
  · simpa only [mapPacket,mapMask_m,mapMask_e] using congrArg f hr
  · intro he
    apply hNe
    apply hf
    simpa only [mapPacket,mapMask_e] using he


theorem mapMask_injective (f : G→*H) (hf : Function.Injective f) :
    Function.Injective (mapMask f) := by
  intro x y h
  exact Prod.ext (hf (congrArg (fun z : OriginalMask H=>z.1) h))
    (hf (congrArg (fun z : OriginalMask H=>z.2) h))

theorem mapMask_guard_reflect (f : G→*H) (hf : Function.Injective f) {refs X : OriginalMask G}
    (h : maskGuard (mapMask f refs) (mapMask f X)) : maskGuard refs X := by
  have hcomm (a b : G) : commutator (f a) (f b)=f (commutator a b) := by simp [commutator]
  refine ⟨hf ?_,hf ?_,hf ?_⟩
  · simpa only [mapMask,hcomm,map_one] using h.1
  · simpa only [mapMask,hcomm,map_one] using h.2.1
  · simpa only [mapMask,hcomm] using h.2.2

theorem mapPacket_guarded_reflect (f : G→*H) (hf : Function.Injective f) {p : IntervalMaskPacket G}
    (h : (mapPacket f p).guarded) : p.guarded :=
  fun i=>mapMask_guard_reflect f hf (h i)

theorem intervalPhi_reflect (f : G→*H) (hf : Function.Injective f)
    (bit : Bool) {p q : IntervalMaskPacket G}
    (h : phi bit (mapPacket f p) (mapPacket f q)) : phi bit p q := by
  cases bit with
  | false =>
    obtain ⟨hr,hp,hq,he⟩ := h
    refine ⟨mapMask_injective f hf hr,mapPacket_guarded_reflect f hf hp,
      mapPacket_guarded_reflect f hf hq,hf ?_⟩
    simpa only [mapPacket,mapMask_m,mapMask_e] using he
  | true =>
    obtain ⟨hr,hp,hq,he,h₁,h₂⟩ := h
    refine ⟨mapMask_injective f hf hr,mapPacket_guarded_reflect f hf hp,
      mapPacket_guarded_reflect f hf hq,hf ?_,hf ?_,hf ?_⟩
    · simpa only [mapPacket,mapMask_m,mapMask_e] using he
    · simpa only [mapPacket,mapMask_m] using h₁
    · simpa only [mapPacket,mapMask_m] using h₂

theorem intervalPsiBody_reflect (f : G→*H) (hf : Function.Injective f)
    {a c d : IntervalMaskPacket G} {D D' : OriginalMask G}
    (h : psiBody (mapPacket f a) (mapPacket f c) (mapPacket f d) (mapMask f D) (mapMask f D')) :
    psiBody a c d D D' := by
  obtain ⟨hD,hD',hEq,hl,hr,hNe⟩ := h
  refine ⟨mapMask_guard_reflect f hf hD,mapMask_guard_reflect f hf hD',hf ?_,hf ?_,hf ?_,?_⟩
  · simpa only [mapPacket,mapMask_m] using hEq
  · simpa only [mapPacket,mapMask_m,mapMask_e] using hl
  · simpa only [mapPacket,mapMask_m,mapMask_e] using hr
  · intro he
    apply hNe
    simpa only [mapPacket,mapMask_e] using congrArg f he

end IntervalMaskPacket

end InvariantsUniversality.OneHornD8
