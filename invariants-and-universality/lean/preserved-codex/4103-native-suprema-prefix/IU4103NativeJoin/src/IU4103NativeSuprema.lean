import IU4103Join
import IU4102Occupied
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ R j U u' v d e S T A B D J K P t b : V}

/-- The printed supremum in the model ordinal order, also for empty U. -/
def ordinalSupremum (j U u : V) : Prop :=
  ord u ∧ ∀ b, ord b → (le u b ↔ ∀ i v, i ∈ U → val j i v → le v b)

theorem supIsOrdinalSupremum (H : ZF V) (oa : ord a) (g : vector j θ a) :
    sup j U u' ↔ ordinalSupremum j U u' := by
  have direct {u : V} (s : sup j U u) : ordinalSupremum j U u := by
    have ou := ordSup oa g s
    refine ⟨ou,?_⟩
    intro c oc
    constructor
    · intro uc i v iU iv
      exact leSub H (ordLe oa (typed g iv).2) oc
        (subTrans (boundSup s i v iU iv) (subOfLe oc uc))
    · intro bound
      exact leSub H ou oc (supBound s (fun i v iU iv => subOfLe oc (bound i v iU iv)))
  refine ⟨direct,?_⟩
  intro least
  obtain ⟨s,hs,_⟩ := supExists H oa g U
  have e := direct hs
  have eq : u' = s := antisymm H
    ((least.2 _ e.1).mpr ((e.2 _ e.1).mp (.inr rfl)))
    ((e.2 _ least.1).mpr ((least.2 _ least.1).mp (.inr rfl)))
  exact eq.symm ▸ hs

/-- Two internal functions on the full power set. J reads j(U) and D reads
the order type of the remaining interval. No vector or injection is
chosen afresh for a given observation. -/
structure SupremumTables (a θ j J D : V) : Prop where
  cuts : graph J (fun U => sub U θ) (fun u => le u a)
  tails : graph D (fun U => sub U θ) (fun d => le d a)
  cutValue : ∀ U u, val J U u ↔ sub U θ ∧ sup j U u
  leastUpper : ∀ U u, val J U u ↔ sub U θ ∧ ordinalSupremum j U u
  tailValue : ∀ U u d, val J U u → (val D U d ↔ tail u a d)

theorem supremumTablesExist (H : ZF V) (oa : ord a) (g : vector j θ a) :
    ∃ J D, SupremumTables a θ j J D := by
  have dom : internal (fun U => sub U θ) := H.2.2.2.2.2.1 θ
  obtain ⟨J,hJ,cuts⟩ := makeGraph (B:=fun u => le u a) H dom (sup j)
    (ex (both (pairF 1 2 0) (supF 3 2 0))) (fun _ => j)
    (by intros; simp only [exS,andS,pairS,supS,push])
    (fun _ _ _ s => leSub H (ordSup oa g s) oa (subSup oa g s)) (by
      intro U _
      obtain ⟨u,s,_⟩ := supExists H oa g U
      exact ⟨u,fun _ => ⟨fun p => supEq H p s,fun e => e.symm ▸ s⟩⟩)
  obtain ⟨D,hD,tails⟩ := makeGraph (B:=fun d => le d a) H dom
    (fun U d => ∃ u, val J U u ∧ tail u a d)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (tailF 0 5 1)))))
    (push J (fun _ => a)) (by intros; simp only [exS,andS,pairS,valS,tailS,push])
    (fun _ _ _ ⟨_,_,t⟩ => lengthLe H oa t) (by
      intro U hU
      obtain ⟨u,v⟩ := total hJ hU
      obtain ⟨d,l⟩ := tailExists H u oa
      refine ⟨d,fun y => ⟨?_,fun e => ⟨u,v,e.symm ▸ l⟩⟩⟩
      rintro ⟨u',v',t⟩
      exact tailUnique H ((unique hJ v' v) ▸ t) l)
  refine ⟨J,D,hJ,hD,cuts,?_,?_⟩
  · intro U u
    exact (cuts U u).trans (and_congr_right fun _ => supIsOrdinalSupremum H oa g)
  · intro U u d v
    refine (tails U d).trans ⟨?_,fun l => ⟨(typed hJ v).1,u,v,l⟩⟩
    rintro ⟨_,x,v',t⟩
    exact (unique hJ v' v) ▸ t

theorem emptyObservation (H : ZF V) (oa : ord a) (tables : SupremumTables a θ j J D)
    (h : void U) : val J U U ∧ val D U a := by
  have s : sup j U U := by
    intro x
    refine ⟨fun xu => (h x xu).elim,?_⟩
    rintro ⟨i,_,iU,_⟩
    exact (h i iU).elim
  have cut := (tables.cutValue U U).mpr ⟨fun i iU => (h i iU).elim,s⟩
  exact ⟨cut,(tables.tailValue _ _ _ cut).mpr (initialTail H oa h)⟩

theorem antitoneResiduals (H : ZF V) (tables : SupremumTables a θ j J D)
    (st : sub S T) (hs : val D S d) (ht : val D T e) : le e d := by
  obtain ⟨x,vx⟩ := total tables.cuts (typed tables.tails hs).1
  obtain ⟨y,vy⟩ := total tables.cuts (typed tables.tails ht).1
  have sx := ((tables.cutValue _ _).mp vx).2
  have sy := ((tables.cutValue _ _).mp vy).2
  have xy : sub x y := supBound sx (fun i v iS iv => boundSup sy i v (st i iS) iv)
  exact tailAntitone H xy ((tables.tailValue _ _ _ vy).mp ht) ((tables.tailValue _ _ _ vx).mp hs)

end IU4103
