import IU611MartinResult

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


/- The natural number map between the two actual structures.
This works for nonstandard natural numbers as well. -/
open IU823FO


variable (J : Inclusion N M)
abbrev Numbers (M : Sets.{u}) [ZF M] := Martin.Num M
abbrev Program (M : Sets.{u}) [ZF M] := Fn (machine M)

def liftN (i : Numbers N) : Numbers M :=
  ⟨J.up i.v,by change M.mem _ M.omega;rw [←J.omega];exact J.mem.mpr i.ok⟩

theorem liftInj {i j : Numbers N} (e : liftN J i = liftN J j) : i = j :=
  IU823FO.N.ext (J.injective (congrArg IU823FO.N.v e))

theorem liftSurj (i : Numbers M) : ∃ j, liftN J j = i := by
  have k : M.mem i.v (J.up N.omega) := J.omega.symm ▸ i.ok
  obtain ⟨x,m,e⟩ := (J.members ..).mp k
  exact ⟨⟨_,m⟩,IU823FO.N.ext e⟩

theorem liftLt {i j : Numbers N} : liftN J i < liftN J j ↔ i < j := J.mem
theorem liftZero : liftN J 0 = 0 := IU823FO.N.ext J.empty
theorem liftSucc (i : Numbers N) : liftN J (S i) = S (liftN J i) := IU823FO.N.ext J.succ

theorem edgeSource (f x : N.obj) (m : M.atPair (J.up f) (J.up x) y) :
    ∃ b, J.up b = y ∧ N.atPair f x b := by
  obtain ⟨a,_,e⟩ := (J.members _ _).mp m
  obtain ⟨b,_,p⟩ := (J.members _ a).mp
    (show M.mem (M.pair (J.up x) y) (J.up a) from by
      rw [e];exact (z.pair_spec ..).mpr (.inr rfl))
  obtain ⟨c,_,rfl⟩ := (J.members _ b).mp
    (show M.mem y (J.up b) from by rw [p];exact (z.pair_spec ..).mpr (.inr rfl))
  exact ⟨_,rfl,J.edge.mp m⟩

theorem readUp (f x : N.obj) : J.up (read (machine N) f x) = read (machine M) (J.up f) (J.up x) := by
  change J.up (pick N.empty (N.atPair f x)) = pick M.empty (M.atPair (J.up f) (J.up x))
  apply (pick_iff M.empty (M.atPair (J.up f) (J.up x)) _).mpr
  rcases (pick_iff N.empty (N.atPair f x) _).mp rfl with ⟨p,q⟩|⟨p,q⟩
  · refine .inl ⟨J.edge.mpr p,fun a h => ?_⟩
    obtain ⟨_,rfl,k⟩ := edgeSource J f x h
    exact congrArg _ (q _ k)
  refine .inr ⟨(congrArg _ p).trans J.empty,?_⟩
  rintro ⟨_,m,u⟩
  obtain ⟨_,rfl,k⟩ := edgeSource J f x m
  exact q ⟨_,k,fun _ h => J.injective (u _ (J.edge.mpr h))⟩

theorem valUp (f : N.obj) (i : Numbers N) :
    liftN J (IU823FO.val (machine N) f i) =
    IU823FO.val (machine M) (J.up f) (liftN J i) := by
  change liftN J (asN (machine N) (read (machine N) f i.v)) =
    asN (machine M) (read (machine M) (J.up f) (J.up i.v))
  rw [←readUp J f i.v]
  generalize read (machine N) f i.v = a
  have h : (machine M).mem (J.up a) (machine M).omega ↔ (machine N).mem a (machine N).omega := by
    change M.mem _ M.omega ↔ _
    rw [←J.omega];exact J.mem
  unfold asN
  by_cases k : (machine N).mem a (machine N).omega
  · rw [dite_eq_left k,dite_eq_left (h.mpr k)];rfl
  rw [dite_eq_right k,dite_eq_right (fun e => k (h.mp e))]
  exact liftZero J

end IU611.Hjorth
