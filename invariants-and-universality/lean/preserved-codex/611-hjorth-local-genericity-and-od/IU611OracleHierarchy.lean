import IU611OracleSeed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {u : M.obj}

theorem tapeOrd (a : Tape M) : Ordinals M a.v := fun _ h => natOrdinal (a.sub _ h)

theorem degreeInside (ht : M.isTrans t) {a : Tape M} (ha : Inner M t a.v) :
    Inner M t (IU823FO.degree a) := by
  let N := model ht
  haveI : ZF N := modelZF ht
  let J := inc ht
  have k : M.sub (J.up ⟨a.v,ha⟩) (J.up N.omega) := a.sub
  let r : Tape N := ⟨⟨a.v,ha⟩,J.sub.mp k⟩
  have eq : liftTape J r = a := IU823FO.Real.ext rfl
  have p : Inner M t (J.up (IU823FO.degree r)) := (IU823FO.degree r).property
  rwa [degreeUp J,eq] at p

/-- The full-degree and individual-oracle constructions have identical inner classes. -/
theorem degreeHierarchy {a : Tape M} (hu : Ordinals M u)
    (s : Seed M u (IU823FO.degree a) t) (w : Seed M u a.v v) :
    Inner M t = Inner M v := by
  have ha : Inner M t a.v := lowerTape (IU823FO.TLe.refl a) s
  have hd := degreeInside w.2.1 w.degree
  have tv := embedSeed s.2.1 s.param ha hu (tcOrdInside s.2.1 ha (tapeOrd a)) w
  have vt := embedSeed w.2.1 w.param hd hu (tcDegInside w.2.1 hd (degOrd a)) s
  exact funext fun _ => propext ⟨embedInner w.2.1 vt,embedInner s.2.1 tv⟩

theorem oracleAgreement {a b : Tape M} (hu : Ordinals M u)
    (eq : IU823FO.degree a = IU823FO.degree b) (g : Seed M u a.v t) (h : Seed M u b.v v) :
    Inner M t = Inner M v := by
  obtain ⟨_,s⟩ := tcExists (M.pair u (IU823FO.degree a))
  have w := degreeHierarchy hu s g
  rw [eq] at s
  exact w.symm.trans (degreeHierarchy hu s h)

theorem sameDefinition (eq : Inner M t = Inner M v) :
    LocalAt M t u i x ↔ LocalAt M v u i x := by
  unfold LocalAt InL
  rw [eq]

theorem restrictedInvariant (ht : M.isTrans t) {C R A : (model ht).obj}
    (k : Restricts (inc ht) c r C R) (h : LocalInvariant M c r t ((inc ht).up A)) :
    Invariant (model ht) C R A := by
  let J := inc ht
  haveI : ZF (model ht) := modelZF ht
  refine ⟨fun _ m => (k.2.2.1 _).mpr (h.1 _ (J.mem.mpr m)),
    fun e => h.2.1 ((congrArg J.up e).trans J.empty),?_⟩
  intro X Y hx hy m
  exact h.2.2 _ _ ((k.2.2.1 _).mp hx) ((k.2.2.1 _).mp hy) X.property Y.property
    ((k.2.2.2 _ _ hx hy).mp m)

theorem pairBlind (h : LocalPair M c r u x y v) : Blind M c r u x y v := by
  refine ⟨fun t s => ?_,fun t s => ?_,?_⟩
  · obtain ⟨_,_,X,_,p,_⟩ := h t s
    exact p ▸ (show Inner M t ((inc s.2.1).up X) from X.property)
  · obtain ⟨_,_,_,Y,_,p,_⟩ := h t s
    exact p ▸ (show Inner M t ((inc s.2.1).up Y) from Y.property)
  rintro ⟨i,b,⟨oi,t,s,l,m⟩,ne⟩
  obtain ⟨C,R,X,Y,rfl,rfl,k,_,_,_,_,tw,_⟩ := h t s
  let N := model s.2.1
  haveI : ZF N := modelZF _
  let B : N.obj := ⟨b,l.1⟩
  let I : N.obj := ⟨i,innerOrdinal s.2.1 oi⟩
  have ev := (localAtIff s.2.1 ⟨u,s.param⟩ I B).mp l
  have od := ordinalDecoding.mpr ⟨_,(innerOrdinalIff s.2.1 I).mp oi,ev⟩
  exact ne (tw.2.2.2 B (restrictedInvariant s.2.1 k m) od)

theorem shiftBlind (h : Blind M c r u x y d) (s : Seed M u d t) (w : Seed M u e v)
    (eq : Inner M t = Inner M v) : Blind M c r u x y e := by
  refine ⟨fun t' k => ?_,fun t' k => ?_,?_⟩
  · obtain rfl := tcUnique w k
    rw [←eq];exact h.1 _ s
  · obtain rfl := tcUnique w k
    rw [←eq];exact h.2.1 _ s
  rintro ⟨i,b,⟨oi,v',k,l,m⟩,ne⟩
  obtain rfl := tcUnique w k
  refine h.2.2 ⟨i,b,⟨oi,t,s,(sameDefinition eq).mpr l,?_⟩,ne⟩
  unfold LocalInvariant
  rw [eq]
  exact m

end IU611.Hjorth
