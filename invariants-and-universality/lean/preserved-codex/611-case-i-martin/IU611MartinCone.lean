import IU611MartinRun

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

/- The full internal degree set, its cones, and the Martin ultrafilter. -/

def Degrees (M : Sets.{u}) [ZF M] (d : M.obj) :=
  ∀ u, M.mem u d ↔ ∃ r : Tape M, u = IU823FO.degree r

theorem degreesExist (M : Sets.{u}) [Z : ZF M] : ∃ d, Degrees M d := by
  obtain ⟨b,hb⟩ := powerMaps (M:=M) M.omega M.omega
  obtain ⟨d,hd⟩ := replace b (R:=Deg M) (by apply degD <;> repeat' foStep)
    (fun _ _ => ⟨_,rfl,fun _ e => e⟩)
  refine ⟨_,fun u => (hd u).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,_,h⟩
    exact ⟨_,h⟩
  rintro ⟨r,rfl⟩
  obtain ⟨x,hx,h⟩ := represents r
  exact ⟨_,(hb _).mpr hx,congrArg IU823FO.degree h.symm⟩

theorem Degrees.mem (hd : Degrees M d) (r : Tape M) : M.mem (IU823FO.degree r) d :=
  (hd _).mpr ⟨_,rfl⟩

def Large (M : Sets.{u}) [ZF M] (P : M.obj → Prop) :=
  ∃ r : Tape M, ∀ t : Tape M, IU823FO.TLe r t → P (IU823FO.degree t)

def BaseAt (M : Sets.{u}) [ZF M] (P : M.obj → Prop) (x : M.obj) :=
  ∀ y, Baire M y → Le M x y → ∀ u, Deg M y u → P u

variable {P Q : M.obj → Prop}

theorem baseAtIff : BaseAt M P x ↔
    ∀ t : Tape M, IU823FO.TLe (real M x) t → P (IU823FO.degree t) := by
  constructor
  · intro h t ht
    obtain ⟨y,hy,rfl⟩ := represents t
    exact h _ hy ht _ rfl
  rintro h y _ l u rfl
  exact h _ l

theorem largeIff : Large M P ↔ ∃ x, Baire M x ∧ BaseAt M P x := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨x,hx,rfl⟩ := represents r
    exact ⟨_,hx,baseAtIff.mpr h⟩
  rintro ⟨_,_,h⟩
  exact ⟨_,baseAtIff.mp h⟩

theorem Large.mp (h : Large M P)
    (k : ∀ r : Tape M, P (IU823FO.degree r) → Q (IU823FO.degree r)) : Large M Q := by
  obtain ⟨r,f⟩ := h
  exact ⟨_,fun t l => k t (f t l)⟩

theorem Large.meet (h : Large M P) (k : Large M Q) : Large M (fun i => P i ∧ Q i) := by
  obtain ⟨r,f⟩ := h
  obtain ⟨s,g⟩ := k
  exact ⟨IU823FO.join r s,fun t l =>
    ⟨f _ ((IU823FO.join_l ..).trans l),g _ ((IU823FO.join_r ..).trans l)⟩⟩

theorem Large.point (h : Large M P) : ∃ r : Tape M, P (IU823FO.degree r) := by
  obtain ⟨r,f⟩ := h
  exact ⟨_,f _ (IU823FO.TLe.refl r)⟩

theorem Large.exclusive (h : Large M P) (k : Large M (fun i => ¬ P i)) : False := by
  obtain ⟨_,p,n⟩ := (h.meet k).point
  exact n p

theorem everywhere (h : ∀ r : Tape M, P (IU823FO.degree r)) : Large M P :=
  ⟨⟨M.empty,fun _ e => (z.empty_spec _ e).elim⟩,fun t _ => h t⟩

def JoinDegree (M : Sets.{u}) [ZF M] (x y i : M.obj) :=
  ∃ w, Baire M w ∧ Deg M w i ∧ Le M x w ∧ Le M y w ∧
    ∀ t, Baire M t → Le M x t → Le M y t → Le M w t

theorem joinDegreeIff : JoinDegree M x y i ↔
    i = IU823FO.degree (IU823FO.join (real M x) (real M y)) := by
  constructor
  · rintro ⟨w,_,rfl,k,l,z⟩
    apply (IU823FO.degree_eq ..).mpr
    refine ⟨?_,IU823FO.join_le k l⟩
    obtain ⟨t,ht,eq⟩ := represents (IU823FO.join (real M x) (real M y))
    rw [← eq]
    apply z _ ht <;> unfold Le <;> rw [eq]
    · exact IU823FO.join_l ..
    exact IU823FO.join_r ..
  rintro rfl
  obtain ⟨w,hw,eq⟩ := represents (IU823FO.join (real M x) (real M y))
  refine ⟨_,hw,congrArg IU823FO.degree eq.symm,?_,?_,?_⟩
  all_goals unfold Le;rw [eq]
  · exact IU823FO.join_l ..
  · exact IU823FO.join_r ..
  exact fun _ _ k l => IU823FO.join_le k l

macro "coneStep" : tactic => `(tactic|
  first | apply degD | apply leD | foStep)

theorem dichotomy (ad : AD M) (defP : DefPred M P) :
    Large M P ∨ Large M (fun i => ¬ P i) := by
  obtain ⟨b,hb⟩ := powerMaps (M:=M) M.omega M.omega
  have sp : Space M b := hb
  let R := fun x y => ∃ i, JoinDegree M x y i ∧ P i
  have d : DefRel M R := by
    apply D.binary
    unfold R JoinDegree Baire
    repeat' first | apply one defP | coneStep
  obtain ⟨a,ha,e⟩ := binarySet b d
  have spec (x y) (hx : M.mem x b) (hy : M.mem y b) :
      M.atPair a x y ↔ P (IU823FO.degree (IU823FO.join (real M x) (real M y))) := by
    rw [e x y hx hy]
    simp only [R,joinDegreeIff]
    exact ⟨fun ⟨_,h,k⟩ => h ▸ k,fun k => ⟨_,rfl,k⟩⟩
  rcases ad b sp a ha with ⟨f,hf,c,w⟩|⟨f,hf,c,w⟩
  · refine .inl ⟨IU823FO.code (response M f),fun r l => ?_⟩
    have hr := (hb _).mpr (mapOfGraph (IU823FO.bitIn r).graph)
    have p := (spec _ _ (hf.2 _ hr).1 hr).mp (w _ hr)
    rw [tapeGraph] at p
    have eq := (IU823FO.degree_eq _ r).mpr
      ⟨IU823FO.join_le (causalResponse sp hf c r l) (IU823FO.TLe.refl _),IU823FO.join_r ..⟩
    exact eq ▸ p
  refine .inr ⟨IU823FO.code (response M f),fun r l h => ?_⟩
  have hr := (hb _).mpr (mapOfGraph (IU823FO.bitIn r).graph)
  apply w _ hr
  apply (spec _ _ hr (hf.2 _ hr).1).mpr
  rw [tapeGraph]
  have eq := (IU823FO.degree_eq _ r).mpr
    ⟨IU823FO.join_le (IU823FO.TLe.refl _) (causalResponse sp hf c r l),IU823FO.join_l ..⟩
  exact eq.symm ▸ h

theorem countableMeet (ad : AD M) {U : M.obj → M.obj → Prop} (d : DefRel M U)
    (h : ∀ i, M.mem i M.omega → Large M (U i)) :
    Large M (fun a => ∀ i, M.mem i M.omega → U i a) := by
  obtain ⟨b,hb⟩ := powerMaps (M:=M) M.omega M.omega
  have sp : Space M b := hb
  let R := fun i => BaseAt M (U i)
  have dr : DefRel M R := by
    apply D.binary
    unfold R BaseAt Baire
    repeat' first | apply two d | coneStep
  obtain ⟨s,hs,k⟩ := countableChoice ad sp dr (fun i hi => by
    obtain ⟨x,hx,l⟩ := largeIff.mp (h i hi)
    exact ⟨_,(sp _).mpr hx,l⟩)
  obtain ⟨r,hr⟩ := joinedBound (graph hs)
  refine ⟨r,fun t lt i hi => ?_⟩
  have g := k i hi
  rw [getMap hs hi] at g
  exact baseAtIff.mp g t ((hr i hi).trans lt)

end IU611.Martin
