import IU13BLTraceTotal

/-! Inside the receiving model, compose the shared source coordinate
of a translation and a value certificate. This avoids any recursion
over the external interpretation of the name relation. -/
namespace IU13B1.Large.Lift.Relabel
open IU16410 IU16410.ZFCModel Emb.Eval
variable {E : ZFCModel.{0}} {G T R a u y : E.obj}

def MatchesChildren (E : ZFCModel.{0}) (G T R : E.obj) :=
  ∀ a u, E.atPair R a u →
    (∀ c, Child E G a c → ∃ v, E.atPair R c v ∧ Child E T u v) ∧
    (∀ v, Child E T u v → ∃ c, E.atPair R c v ∧ Child E G a c)

theorem join (E : ZFCModel.{0}) (R F : E.obj) :
    ∃ K, ∀ v z, E.atPair K v z ↔ ∃ c, E.atPair R c v ∧ E.atPair F c z := by
  obtain ⟨K,t⟩ := E.relate (E.sUnion (E.sUnion R)) (E.sUnion (E.sUnion F))
    (push R (E.env F)) (fun s => ∃ c, E.atPair (s 2) c (s 0) ∧ E.atPair (s 3) c (s 1))
    (by int16410)
  change E.Rel _ _ K (fun v z => ∃ c, E.atPair R c v ∧ E.atPair F c z) at t
  refine ⟨K,fun v z => ?_⟩
  constructor
  · intro h
    obtain ⟨x,y,mx,my,e⟩ := t.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) e
    exact (t.2 _ _ mx my).mp h
  · rintro ⟨c,g,k⟩
    exact (t.2 _ _ (second g) (second k)).mpr ⟨c,g,k⟩

theorem MatchesChildren.value (r : MatchesChildren E G T R) (p : E.atPair R a u)
    (v : Value E G a y) : Value E T u y := by
  obtain ⟨F,h,k⟩ := v
  obtain ⟨K,t⟩ := join E R F
  refine ⟨K,?_,(t _ _).mpr ⟨a,p,k⟩⟩
  intro x z m
  obtain ⟨b,bx,bz⟩ := (t x z).mp m
  constructor
  · intro d l
    obtain ⟨c,cd,bc⟩ := (r _ _ bx).2 d l
    obtain ⟨w,cw,wz⟩ := (h _ _ bz).1 c bc
    exact ⟨w,(t _ _).mpr ⟨c,cd,cw⟩,wz⟩
  · intro w wz
    obtain ⟨c,bc,cw⟩ := (h _ _ bz).2 w wz
    obtain ⟨d,cd,l⟩ := (r _ _ bx).1 c bc
    exact ⟨d,l,(t _ _).mpr ⟨c,cd,cw⟩⟩

end IU13B1.Large.Lift.Relabel
