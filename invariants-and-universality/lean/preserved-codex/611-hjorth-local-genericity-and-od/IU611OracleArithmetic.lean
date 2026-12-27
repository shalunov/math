import IU611OracleNumbers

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


theorem liftIter {step : Numbers N → Numbers N → Numbers N}
    {outer : Numbers M → Numbers M → Numbers M}
    (d : Step step) (eq : ∀ i j, liftN J (step i j) = outer (liftN J i) (liftN J j))
    (i n : Numbers N) :
    liftN J (iter i step n) = iter (liftN J i) outer (liftN J n) := by
  obtain ⟨f,h⟩ := trace_exists i d n
  let F := J.up f
  have w : Trace (liftN J i) outer (liftN J n) F := by
    constructor
    · rw [←liftZero J,←valUp J f,h.1]
    intro j hj
    obtain ⟨k,rfl⟩ := liftSurj J j
    rw [←liftSucc J,←valUp J f,←valUp J f,h.2 _ ((liftLt J).mp hj),eq]
  rw [h.unique,w.unique,valUp J f]

theorem plusUp (i j : Numbers N) :
    liftN J (plus i j) = plus (liftN J i) (liftN J j) :=
  liftIter J stS (fun _ _ => liftSucc J _) i j

theorem triUp (i : Numbers N) : liftN J (tri i) = tri (liftN J i) := by
  have h := liftIter J (step:=fun i j => plus j (S i)) (outer:=fun i j => plus j (S i)) stT
    (fun i j => by rw [plusUp J,liftSucc J]) 0 i
  rw [liftZero J] at h
  exact h

theorem cpUp (i j : Numbers N) : liftN J (cp i j) = cp (liftN J i) (liftN J j) := by
  unfold cp
  rw [plusUp J,triUp J,plusUp J]

theorem pickUp (p : Numbers N → Prop) (q : Numbers M → Prop)
    (eq : ∀ i, p i ↔ q (liftN J i)) : liftN J (pick 0 p) = pick 0 q := by
  apply (pick_iff 0 q _).mpr
  rcases (pick_iff 0 p _).mp rfl with ⟨h,u⟩|⟨h,u⟩
  · refine .inl ⟨(eq _).mp h,fun i hi => ?_⟩
    obtain ⟨_,rfl⟩ := liftSurj J i
    exact congrArg _ (u _ ((eq _).mpr hi))
  refine .inr ⟨(congrArg _ h).trans (liftZero J),?_⟩
  rintro ⟨i,m,v⟩
  obtain ⟨_,rfl⟩ := liftSurj J i
  exact u ⟨_,(eq _).mpr m,fun _ k => liftInj J (v _ ((eq _).mp k))⟩

theorem loUp (i : Numbers N) : liftN J (lo i) = lo (liftN J i) := by
  apply pickUp J
  intro a
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,(cpUp J a b).symm⟩
  rintro ⟨b,e⟩
  obtain ⟨b,rfl⟩ := liftSurj J b
  exact ⟨_,liftInj J ((cpUp J a b).trans e)⟩

theorem hiUp (i : Numbers N) : liftN J (hi i) = hi (liftN J i) := by
  apply pickUp J
  intro b
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,(cpUp J a b).symm⟩
  rintro ⟨a,e⟩
  obtain ⟨a,rfl⟩ := liftSurj J a
  exact ⟨_,liftInj J ((cpUp J a b).trans e)⟩

def Follows (J : Inclusion N M) (f : Program N) (g : Program M) :=
  ∀ i, liftN J (f i) = g (liftN J i)

def liftTape (x : Tape N) : Tape M :=
  ⟨J.up x.v,by change M.sub _ M.omega;rw [←J.omega];exact J.sub.mpr x.sub⟩

theorem bitUp (x : Tape N) : Follows J (bit x) (bit (liftTape J x)) := by
  intro i
  unfold bit
  have h : (machine M).mem (liftN J i).v (liftTape J x).v ↔ (machine N).mem i.v x.v := J.mem
  by_cases p : (machine N).mem i.v x.v
  · rw [ite_eq_left p,ite_eq_left (h.mpr p)]
    exact IU823FO.N.ext (oneUp J)
  rw [ite_eq_right p,ite_eq_right (fun q => p (h.mp q)),liftZero J]

end IU611.Hjorth
