import ExactForward

/-! The increasing sequence at an isolated member is constructed in M
by bounded recursion on the true natural-number ordinal, above the gap. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}} {C : Set (Set.Iic δ)}

def Past (X p y : ZFSet.{u}) := ∀ z ∈ X, z ∈ p → z ∈ y

def Rung (X p H i F y : ZFSet.{u}) :=
  (AboveEarlier p F i y ∧ Past X p y) ∧ ∃ t ∈ p, pair i t ∈ H ∧ t ∈ y

def CodedLadder (X p F : ZFSet.{u}) :=
  Cofinal Ω p F ∧ ∀ i ∈ Ω, ∀ y ∈ p, pair i y ∈ F → AboveEarlier p F i y ∧ Past X p y

section
variable {A : Type (u+1)} {c : Env M A} {d e l s t r : A → ZFSet.{u}} (W : Space M)
include W

def pastTest (hx : Slot c d) (hp : Slot c e) (hy : Slot c l) :
    Test c (fun w => Past (d w) (e w) (l w)) :=
  Test.every W hx ((Test.mem Slot.new hp.up).imp (Test.mem Slot.new hy.up))

def rungTest (hx : Slot c d) (hp : Slot c e) (hh : Slot c l)
    (hi : Slot c s) (hf : Slot c t) (hy : Slot c r) :
    Test c (fun w => Rung (d w) (e w) (l w) (s w) (t w) (r w)) :=
  ((aboveTest W hp hf hi hy).and (pastTest W hx hp hy)).and
    (Test.someIn W hp ((Test.edge W hi.up Slot.new hh.up).and (Test.mem Slot.new hy.up)))

def codedLadderTest (hx : Slot c d) (hp : Slot c e) (hf : Slot c l)
    (hw : Slot c (fun _ => Ω)) :
    Test c (fun w => CodedLadder (d w) (e w) (l w)) :=
  (Test.cof W hw hp hf).and
    (Test.every W hw (Test.every W hp.up
      ((Test.edge W Slot.new.up Slot.new hf.up.up).imp
        ((aboveTest W hp.up.up hf.up.up Slot.new.up Slot.new).and
          (pastTest W hx.up.up hp.up.up Slot.new)))))
end

theorem rung_defined (W : Space M) (hw : Ω ∈ M) (hx : X ∈ M) (hp : i ∈ M) (hf : f ∈ M) :
    Defined M Ω i (Rung X i f) := by
  intro Y ym
  have v := (two hx hp).cons hf
  exact relation W (W.prod hw ym) hp v _
    (splitTest W Slot.new.up
      (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) a b => Rung X i f a b w.1)
      (rungTest W (parameter v 1).up.up.up.up (parameter v 2).up.up.up.up
        (parameter v 0).up.up.up.up Slot.new.up Slot.new Slot.new.up.up))

theorem make_ladder (W : Space M) (hw : Ω ∈ M) (hc : GroundClosed M C)
    (p : Tip C) (ix : Indexed M (ord p.val.val)) :
    ∃ F ∈ M, CodedLadder (closedSet C) (ord p.val.val) F := by
  have cf := hc.2.2 p
  have lim := (countable_limit W hw ix.1 cf).1
  obtain ⟨b,hb,stop⟩ := gap (mt subspace.mpr p.property.2) lim.pos
  obtain ⟨H,hm,cof⟩ := cf.2.1
  have o := ordinal_code p.val.val
  have pl : Limit (ord p.val.val) := by
    refine ⟨⟨_,order_code.mpr hb,rfl⟩,?_⟩
    intro t ht
    obtain ⟨a,ha,rfl⟩ := element ht
    exact ⟨_,order_code.mpr (lim.succ_lt ha),order_code.mpr (lt_succ a)⟩
  have step : ∀ i ∈ Ω, ∀ f ∈ M, Governed i (ord p.val.val) f
      (Rung (closedSet C) (ord p.val.val) H) →
      ∃ y ∈ ord p.val.val, Rung (closedSet C) (ord p.val.val) H i f y := by
    intro i hi f _ g
    obtain ⟨n,rfl⟩ := (natural _).mp hi
    obtain ⟨z,hz,old⟩ := finite_bound o pl n f g.1
    obtain ⟨a,ha,rfl⟩ := element hz
    obtain ⟨t,it,_⟩ := cof.1.2 _ hi
    obtain ⟨w,hw',rfl⟩ := element (pair_mem_prod.mp (cof.1.1 it)).2
    let d := max b (max a w)
    have up := lim.succ_lt (show d < p.val.val from max_lt hb (max_lt ha hw'))
    have hi₁ : a < succ d := (le_max_of_le_right (le_max_left _ _)).trans_lt (lt_succ _)
    have hi₂ : w < succ d := (le_max_of_le_right (le_max_right _ _)).trans_lt (lt_succ _)
    refine ⟨_,order_code.mpr up,⟨?_,?_⟩,_,order_code.mpr hw',it,order_code.mpr hi₂⟩
    · exact fun j hj y _ e => o.2.1 _ (order_code.mpr up) _ (order_code.mpr hi₁) _ (old _ hj _ e)
    · intro y hy yp
      obtain ⟨z,rfl⟩ := ZFSet.mem_range.mp hy
      have le := stop _ ⟨z.val,z.property,rfl⟩ (order_code.mp yp)
      exact order_code.mpr (le.trans_lt ((le_max_left b _).trans_lt (lt_succ d)))
  obtain ⟨F,fm,g⟩ := recursive W hw (ordinal_code _) ix (rung_defined W hw hc.1 ix.1 hm) step
  refine ⟨F,fm,⟨g.1,?_⟩,?_⟩
  · intro z zp
    obtain ⟨i,iw,t,_,it,zt⟩ := cof.2 z zp
    obtain ⟨y,iy,_⟩ := g.1.2 _ iw
    have yp := (pair_mem_prod.mp (g.1.1 iy)).2
    obtain ⟨w,_,iw',wy⟩ := (g.2 i iw y iy).2
    obtain rfl := (cof.1.2 _ iw).unique iw' it
    exact ⟨i,iw,y,yp,iy,.inr (zt.elim (fun e => e.symm ▸ wy) (o.2.1 _ yp _ wy _))⟩
  · intro i iw y _ iy
    obtain ⟨above,past⟩ := (g.2 i iw y iy).1
    exact ⟨fun j ji z zp jz => above _ ji z zp (part_pair.mpr ⟨jz,ji,zp⟩),past⟩

end ClosedSites.Shared
end
