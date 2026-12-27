import GreedyCompare16410
import GreedyNext16410
/-! The coherent union of all constructible partial enumerations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
namespace IU16410.Construct.GreedyOrder
open ZFCModel Test
variable {M : ZFCModel.{0}} {U I T A B r s D x y z : Obj M}

theorem test_run (M : ZFCModel.{0}) (u i t a r : Nat) :
    Test M (fun e => RunOK M (e u) (e i) (e t) (e a) (e r)) := by
  unfold RunOK IWO Pred
  repeat first | apply test_greedy | apply Test.atom | apply Test.eq | apply Test.atp | apply Test.both | apply Test.either | apply Test.iff | apply Test.neg | apply Test.imp | apply Test.every | apply Test.some

theorem pair_bound (hx : mem M x A) (hy : mem M y A) :
    mem M (ordPair M x y) (powerL M (powerL M A)) := by
  apply (obj_power _ _).mpr
  intro p hp
  apply (obj_power _ _).mpr
  intro q hq
  rcases (obj_pair _ _ _).mp hp with rfl|rfl <;>
    rcases (obj_pair _ _ _).mp hq with rfl|rfl <;> assumption

def AllRuns (M : ZFCModel.{0}) (U I T A r : Obj M) :=
  (∀ x, mem M x A ↔ ∃ B s, RunOK M U I T B s ∧ mem M x B) ∧
    ∀ x y, hit M r x y ↔ ∃ B s, RunOK M U I T B s ∧ mem M x B ∧ mem M y B ∧ hit M s x y

theorem union_exists (U I T : Obj M) : ∃ A r, AllRuns M U I T A r := by
  let v := push U (push I (fun _ => T))
  have d : Test M (fun e => ∃ B s, RunOK M (e 1) (e 2) (e 3) B s ∧ mem M (e 0) B) := by
    apply Test.some; apply Test.some; apply Test.both; apply test_run; apply Test.atom
  obtain ⟨p,dp⟩ := d
  obtain ⟨A,a⟩ := obj_separation p v U
  have g : Test M (fun e => ∃ x y B s, RunOK M (e 1) (e 2) (e 3) B s ∧
      mem M x B ∧ mem M y B ∧ hit M s x y ∧ e 0 = ordPair M x y) := by
    apply Test.some; apply Test.some; apply Test.some; apply Test.some
    apply Test.both; apply test_run; inner16410
  obtain ⟨q,dq⟩ := g
  obtain ⟨r,b⟩ := obj_separation q v (powerL M (powerL M U))
  refine ⟨A,r,fun x => ?_,fun x y => ?_⟩
  · have e : p.holds (mem M) (push x v) ↔ ∃ B s, RunOK M U I T B s ∧ mem M x B := dp _
    rw [a,e]
    exact ⟨And.right,fun h => ⟨by obtain ⟨_,_,u,t⟩ := h; exact u.inside t,h⟩⟩
  have e : q.holds (mem M) (push (ordPair M x y) v) ↔
      ∃ u w B s, RunOK M U I T B s ∧ mem M u B ∧ mem M w B ∧ hit M s u w ∧
        ordPair M x y = ordPair M u w := dq _
  unfold hit at *
  rw [b,e]
  constructor
  · rintro ⟨_,u,w,B,s,h,j,k,l,m⟩
    obtain ⟨rfl,rfl⟩ := hit_unique m
    exact ⟨_,_,h,j,k,l⟩
  rintro ⟨B,s,h,j,k,l⟩
  exact ⟨pair_bound (h.inside j) (h.inside k),x,y,_,_,h,j,k,l,rfl⟩

variable (o : M.Ordinal I.val) (f : Functional M T) (v : AllRuns M U I T A r)
include v

theorem AllRuns.subset (h : RunOK M U I T B s) (m : mem M x B) : mem M x A :=
  (v.1 x).mpr ⟨_,_,h,m⟩

include o f

theorem AllRuns.lower (h : RunOK M U I T B s) (m : mem M x B) (y : Obj M) :
    Pred M A r x y ↔ Pred M B s x y := by
  constructor
  · rintro ⟨_,l⟩
    obtain ⟨C,t,k,a,b,e⟩ := (v.2 y x).mp l
    rcases compare_run o f h k with p|p
    · exact ((p x m).2.2.1 _).mpr ⟨a,e⟩
    exact ((p x b).2.2.1 _).mp ⟨a,e⟩
  rintro ⟨n,t⟩
  exact ⟨v.subset h n,(v.2 _ _).mpr ⟨_,_,h,n,m,t⟩⟩

theorem AllRuns.wo : IWO M A r := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x m l
    obtain ⟨_,_,h,a,_,e⟩ := (v.2 _ _).mp l
    exact h.1.1 _ a e
  · intro x y z a b c l e
    obtain ⟨B,s,h,m⟩ := (v.1 _).mp c
    obtain ⟨u,t⟩ := (v.lower o f h m y).mp ⟨b,e⟩
    obtain ⟨p,q⟩ := (v.lower o f h u x).mp ⟨a,l⟩
    exact (v.2 _ _).mpr ⟨_,_,h,p,m,h.1.2.1 x y z p u m q t⟩
  · intro x y a b
    obtain ⟨B,s,h,m⟩ := (v.1 _).mp a
    obtain ⟨C,t,k,n⟩ := (v.1 _).mp b
    have common : ∃ D u, RunOK M U I T D u ∧ mem M x D ∧ mem M y D := by
      rcases compare_run o f h k with p|p
      · exact ⟨_,_,k,(p _ m).2.1,n⟩
      exact ⟨_,_,h,m,(p _ n).2.1⟩
    obtain ⟨D,u,l,g,z⟩ := common
    exact Or.imp_right (Or.imp (fun e => (v.2 _ _).mpr ⟨_,_,l,g,z,e⟩)
      (fun e => (v.2 _ _).mpr ⟨_,_,l,z,g,e⟩)) (l.1.2.2.1 _ _ g z)
  rintro S sub ⟨x,m⟩
  obtain ⟨B,s,h,b⟩ := (v.1 _).mp (sub x m)
  obtain ⟨Q,q⟩ := obj_separation (.mem 0 1) (fun _ => S) B
  have e (z) : mem M z Q ↔ mem M z B ∧ mem M z S := q _
  obtain ⟨y,l,u⟩ := h.1.2.2.2 Q (fun _ a => ((e _).mp a).1) ⟨x,(e _).mpr ⟨b,m⟩⟩
  obtain ⟨n,w⟩ := (e _).mp l
  refine ⟨y,w,fun z p g => ?_⟩
  obtain ⟨i,j⟩ := (v.lower o f h n z).mp ⟨sub _ p,g⟩
  exact u z ((e _).mpr ⟨i,p⟩) j

theorem AllRuns.run : RunOK M U I T A r := by
  refine ⟨v.wo o f,fun x m => ?_⟩
  obtain ⟨B,s,h,n⟩ := (v.1 _).mp m
  obtain ⟨D,d,g⟩ := h.2 x n
  refine ⟨D,fun y => (d y).trans (v.lower o f h n y).symm,greedy_congr g ?_⟩
  intro y z l p
  have j := ((d y).mp l).1
  have b := v.lower o f h ((d z).mp p).1 y
  exact ⟨fun e => (b.mpr ⟨j,e⟩).2,fun e => (b.mp ⟨v.subset h j,e⟩).2⟩

end IU16410.Construct.GreedyOrder
