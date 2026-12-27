import IU891CoinSpace
import IU891CoinLimits
import IU892RationalOrder

/-! Compare the recursive arithmetic of §8.2.2 and the cardinal
    arithmetic of §8.9.2 at the same model naturals. -/
open IU823FO (Model N S)
open IU.SmallTests
open IU822Internal IU822Internal.DiagProb
open IU862.Native.Bridge
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {a b c d f g s t r x y n i j k l μ : M.obj}

local notation "B" => IU892Transfer.native (zf M) (omega M)

theorem mem_coherence (x y : M.obj) : (B).mem x y ↔ M.mem x y := Iff.rfl

theorem sum_iff (hi : M.mem i M.omega) (hj : M.mem j M.omega) (hk : M.mem k M.omega) :
    add i j k ↔ SumNat k i j := by
  let a : N B := ⟨i,hi⟩
  let b : N B := ⟨j,hj⟩
  refine (show add i j k ↔ k = (IU823FO.plus a b).v from add_iff a b).trans ⟨?_,?_⟩
  · intro h
    rw [h]
    exact IU892Transfer.sum_write (zf M) (omega M) a b
  · intro h
    exact congrArg N.v (IU892Transfer.sum_read (zf M) (omega M) ⟨k,hk⟩ a b h)

theorem ratio_iff (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (hk : M.mem k M.omega) (hl : M.mem l M.omega) :
    ratioLT i j k l ↔ RatLess i j k l := by
  let a : N B := ⟨i,hi⟩
  let b : N B := ⟨j,hj⟩
  let c : N B := ⟨k,hk⟩
  let d : N B := ⟨l,hl⟩
  have e (p q : N B) {v : M.obj} : mul p.v q.v v ↔ v = (IU892Transfer.times p q).v := by
    rw [mul_iff p q,IU862.Native.Arithmetic.mul_comm]
    rfl
  refine Iff.trans ?_ (IU892Transfer.rat_cmp (zf M) (omega M) a b c d).symm
  constructor
  · rintro ⟨u,v,h,g,l⟩
    rw [(e a d).mp h,(e c b).mp g] at l
    exact l
  · exact fun h => ⟨_,_,(e a d).mpr rfl,(e c b).mpr rfl,h⟩

theorem rat_iff : fraction i j ↔ RatCode i j M.omega := by
  refine and_congr nat_iff (and_congr nat_iff ⟨?_,?_⟩)
  · exact fun h => Classical.byContradiction fun q => h fun x hx => q ⟨x,hx⟩
  · rintro ⟨x,hx⟩ h
    exact h x hx

theorem unit_cut (h : unitCut r) : UnitCut r M.omega := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨u,v,o,e,l⟩ := h.1 p hp
    exact ⟨u,v,rat_iff.mp e,l,op_iff.mpr (ordered_iff.mp o)⟩
  · intro i j k l e g t
    have a := app_get.mpr g
    have b := (Maximal.app_fraction h a).1
    have c := rat_iff.mp b
    exact app_get.mp ((h.2 _ _ (rat_iff.mpr e)).mpr
      ⟨k,l,b,a,(ratio_iff e.1 e.2.1 c.1 c.2.1).mpr t⟩)
  · intro i j g
    have a := app_get.mpr g
    have b := (Maximal.app_fraction h a).1
    have c := rat_iff.mp b
    obtain ⟨k,l,t,v,e⟩ := (h.2 _ _ b).mp a
    have d := rat_iff.mp t
    exact ⟨k,l,app_get.mp v,(ratio_iff c.1 c.2.1 d.1 d.2.1).mp e⟩

theorem sum_cut (h : sumCut a b r) : AddCuts r a b M.omega := by
  intro i j e
  rw [← app_get,h _ _ (rat_iff.mpr e)]
  constructor
  · rintro ⟨m,n,d,l,hm,hn,x,y,s,t⟩
    have p := rat_iff.mp hm
    have q := (rat_iff.mp hn).1
    have z := nat_iff.mp s.nat.2.2
    exact ⟨d,m,n,l,p,q,z,x.imp id app_get.mp,y.imp id app_get.mp,
      (sum_iff p.1 q z).mp s,(ratio_iff e.1 e.2.1 z p.2.1).mp t⟩
  · rintro ⟨d,m,n,l,p,q,z,x,y,s,t⟩
    exact ⟨m,n,d,l,rat_iff.mpr p,rat_iff.mpr ⟨q,p.2⟩,x.imp id app_get.mpr,
      y.imp id app_get.mpr,(sum_iff p.1 q z).mpr s,(ratio_iff e.1 e.2.1 z p.2.1).mpr t⟩

end IU891.Timed
