import IU611OracleInstruction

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

open IU823FO
variable (J : Inclusion N M)


variable {o f : Program N} {O F : Program M} {W : N.obj}

theorem graphReflect (h : Graph F (J.up W)) :
    Graph (IU823FO.val (machine N) W) W := by
  have m := mapOfGraph h
  have t : N.Map W N.omega N.omega := J.mapDown (by rw [J.omega];exact m)
  exact graphOfMap t

theorem reflectValue (h : Graph F (J.up W)) :
    Follows J (IU823FO.val (machine N) W) F := by
  intro i
  exact (valUp J W i).trans (h.val_eq _)

theorem TableUp (p : Follows J f F) (h : Table W f) : Table (J.up W) F := by
  obtain ⟨b,hb,k⟩ := h
  refine ⟨_,J.mem.mpr hb,fun x => ?_⟩
  change M.mem x (J.up b) ↔ _
  refine (J.members x b).trans ?_
  constructor
  · rintro ⟨_,m,rfl⟩
    obtain ⟨i,rfl⟩ := (k _).mp m
    refine ⟨liftN J i,?_⟩
    rw [←p]
    exact J.ordered
  rintro ⟨i,rfl⟩
  obtain ⟨i,rfl⟩ := liftSurj J i
  exact ⟨_,(k _).mpr ⟨i,rfl⟩,by rw [←p];exact J.ordered⟩

theorem computesDown (ho : Inside o) (p : Follows J o O) (c : Computes O F) :
    ∃ f : Program N, Follows J f F ∧ Computes o f := by
  obtain ⟨W,b⟩ := program_bank ho
  have earlier (g) (h : Table (J.up W) g) :
      ∃ G, (direct J).reverse.Rel g G ∧ Computes o G := by
    obtain ⟨x,m,k⟩ := h
    obtain ⟨a,ha,rfl⟩ := (J.members _ W).mp m
    exact ⟨_,(direct J).reverseRel.mpr (reflectValue J k),
      (finite_execution ho).mpr ((b _).mp ⟨_,ha,graphReflect J k⟩)⟩
  have cl : IU823FO.Closed O (J.up W) := by
    intro t _ e
    have v := (direct J).reverse.relate t
    let target := fun i => (direct J).reverse.send (t ((direct J).reverse.back i))
    have lift : (direct J).reverse.Rel O o := (direct J).reverseRel.mpr p
    have out := Bridge.simulate (A:=target) lift v ho earlier e
    exact TableUp J (((direct J).reverseRel (f:=target) (F:=t)).mp v) ((b _).mpr ((finite_execution ho).mp out))
  obtain ⟨_,v,k⟩ := earlier F (c.2 _ cl)
  exact ⟨_,(direct J).reverseRel.mp v,k⟩

theorem recoverReal (r : Tape M) {g : Program N} (hg : Inside g)
    (p : Follows J g (bit r)) : liftTape J (tape g) = r := by
  apply Real.ext
  apply z.ext
  intro x
  have e (i : Numbers N) : M.mem (J.up i.v) (J.up (tape g).v) ↔ M.mem (J.up i.v) r.v := by
    have k : (direct J).Rel g (bit r) := p
    exact J.mem.trans ((hg.spec.2 i).trans ((not_congr (k.eqZero i)).trans
      (bitMem r (liftN J i)).symm))
  constructor
  · intro h
    obtain ⟨i,m,rfl⟩ := (J.members _ (tape g).v).mp h
    exact (e ⟨i,(tape g).sub _ m⟩).mp h
  intro h
  obtain ⟨i,w⟩ := liftSurj J ⟨_,r.sub _ h⟩
  have l : J.up i.v = x := congrArg IU823FO.N.v w
  rw [←l] at h ⊢
  exact (e i).mpr h

theorem lowerInside {a : Tape N} {r : Tape M} (h : TLe r (liftTape J a)) :
    ∃ y : Tape N, liftTape J y = r ∧ TLe y a := by
  obtain ⟨g,p,hg⟩ := computesDown J (bitIn a) (bitUp J a) h
  have k := recoverReal J r hg.1 p
  have e : g = bit (tape g) := by
    funext i
    apply liftInj J
    rw [p,bitUp J (tape g) i,k]
  exact ⟨_,k,by unfold TLe;rw [←e];exact hg⟩

end IU611.Hjorth
