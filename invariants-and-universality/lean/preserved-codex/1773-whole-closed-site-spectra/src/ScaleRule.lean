import RegularJumps

/-! Ground recursion chooses regular sites beyond a double jump and a cofinal guide. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y n t I U F R : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}}


def PickSite (M D L b g i f r : ZFSet.{u}) :=
  Regular M r ∧ ∃ u ∈ r, ∃ v ∈ r, ∃ w ∈ r,
    D ∈ u ∧ b ∈ u ∧ Initial M u ∧ Next M u v ∧ Next M v w ∧
    AboveEarlier L f i u ∧ ∃ x ∈ L, pair i x ∈ g ∧ x ∈ u

section
variable {A : Type (u+1)} {c : Env M A} {d e l s t p q : A → ZFSet.{u}} (W : Space M)
include W
def pickTest (hd : Slot c d) (hl : Slot c l) (hb : Slot c e) (hg : Slot c s)
    (hi : Slot c t) (hf : Slot c p) (hr : Slot c q) :
    Test c (fun a => PickSite M (d a) (l a) (e a) (s a) (t a) (p a) (q a)) := by
  exact (Test.regular W hr).and (Test.someIn W hr (Test.someIn W hr.up (Test.someIn W hr.up.up
    ((Test.mem hd.up.up.up Slot.new.up.up).and
    ((Test.mem hb.up.up.up Slot.new.up.up).and
    ((Test.initial W Slot.new.up.up).and
    ((Test.next W Slot.new.up.up Slot.new.up).and
    ((Test.next W Slot.new.up Slot.new).and
    ((aboveTest W hl.up.up.up hf.up.up.up hi.up.up.up Slot.new.up.up).and
    (Test.someIn W hl.up.up.up ((Test.edge W hi.up.up.up.up Slot.new hg.up.up.up.up).and
      (Test.mem Slot.new Slot.new.up.up.up))))))))))))
end

theorem pick_defined (W : Space M) (hd : D ∈ M) (hl : L ∈ M)
    (hb : b ∈ M) (hg : g ∈ M) : Defined M D L (PickSite M D L b g) := by
  intro X xm
  have v := ((two hd hl).cons hb).cons hg
  exact relation W (W.prod hd xm) hl v _
    (splitTest W Slot.new.up
      (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i f => PickSite M D L b g i f w.1)
      (pickTest W (parameter v 2).up.up.up.up (parameter v 3).up.up.up.up
        (parameter v 1).up.up.up.up (parameter v 0).up.up.up.up
        Slot.new.up Slot.new Slot.new.up.up))

theorem short_bound (H : Hyp M D L) (hi : i ∈ D) (fm : f ∈ M)
    (fn : IsFunc i L f) : ∃ z ∈ L, AboveEarlier L f i z := by
  by_contra! no
  apply H.cf.2.2 i hi
  refine ⟨f,fm,fn,?_⟩
  intro x hx
  have h := no x hx
  unfold AboveEarlier at h
  push Not at h
  obtain ⟨j,ji,y,yl,jy,k⟩ := h
  refine ⟨j,ji,y,yl,jy,?_⟩
  rcases H.singular.1.1.1.2.2 x hx y yl with lt|eq|gt
  · exact .inr lt
  · exact .inl eq
  exact (k gt).elim

theorem pick_site (W : Space M) (H : Hyp M D L) (bl : b ∈ L)
    (guide : IsFunc D L g) (hi : i ∈ D) (fm : f ∈ M) (fn : IsFunc i L f) :
    ∃ r ∈ L, PickSite M D L b g i f r := by
  have o := H.singular.1.1.1
  have lim := infinite_limit W H.bound H.singular.1
  have ub := initials_unbounded W H
  obtain ⟨z,zl,bound⟩ := short_bound H hi fm fn
  obtain ⟨x,ix,_⟩ := guide.2 i hi
  obtain ⟨a,al,da,ba⟩ := common_bound o lim (index_lt_target H) bl
  obtain ⟨p,pl,xp,zp⟩ := common_bound o lim (pair_mem_prod.mp (guide.1 ix)).2 zl
  obtain ⟨q,ql,aq,pq⟩ := common_bound o lim al pl
  obtain ⟨u,ul,qu,iu⟩ := ub q ql
  obtain ⟨v,⟨vl,uv⟩,_⟩ := ub.successor o ul
  obtain ⟨w,⟨wl,vw⟩,_⟩ := ub.successor o vl
  obtain ⟨r,⟨rl,wr⟩,_⟩ := ub.successor o wl
  have au := o.2.1 _ ul _ qu _ aq
  have pu := o.2.1 _ ul _ qu _ pq
  have du := o.2.1 _ ul _ au _ da
  have zu := o.2.1 _ ul _ pu _ zp
  have uw := o.2.1 _ wl _ vw.1 _ uv.1
  have inc : Ω ⊆ w := fun _ k => o.2.1 _ wl _ uw _ (o.2.1 _ ul _ du _ (index_infinite W H k))
  have inf : Relative.Infinite M w := ⟨vw.2.1,infinite_of_contains (o.sub wl) inc⟩
  exact ⟨r,rl,next_regular W H (W.down H.bound rl) inf wr,
    u,o.2.1 _ rl _ wr.1 _ uw,v,o.2.1 _ rl _ wr.1 _ vw.1,w,wr.1,du,o.2.1 _ ul _ au _ ba,
    iu,uv,vw,fun j ji y yl e => o.2.1 _ ul _ zu _ (bound _ ji _ yl e),
    x,(pair_mem_prod.mp (guide.1 ix)).2,ix,o.2.1 _ ul _ pu _ xp⟩

end ClosedSites.Shared
end
