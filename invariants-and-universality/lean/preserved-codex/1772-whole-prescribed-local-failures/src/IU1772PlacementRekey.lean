import IU1772PlacementBounds
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def TrimSlot (M t A O H B R j C z : ZFSet.{u}) :=
  ∃ K ∈ M, pair j K ∈ B ∧
  ∃ L ∈ M, L = pairSep (StepLe M O) C C ∧
  ∃ F ∈ M, F = guest M t C K ∧
  ∃ Z ∈ M, Z = pull M (prod t t) C H ∧
  ∃ X ∈ M, X = seed A j K C L F Z ∧ pair (pair j X) z ∈ R

def place (M t e V U A O H B R : ZFSet.{u}) :=
  pairSep (fun k z => split M k fun j C => TrimSlot M t A O H B R j C z)
    (prod e V) (prod (prod t t) U)

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W
def trimSlotTest (hx : Slot ctx (fun _ => prod t t)) (ha : Slot ctx a) (ho : Slot ctx o)
    (hh : Slot ctx h) (hb : Slot ctx b) (hr : Slot ctx r) (hj : Slot ctx j)
    (hc : Slot ctx c) (hz : Slot ctx z) :
    Test ctx (fun v => TrimSlot M t (a v) (o v) (h v) (b v) (r v) (j v) (c v) (z v)) :=
  ((Test.edge W hj.up Slot.new hb.up).and
    ((orderTest W ho.up.up hc.up.up Slot.new).and
      ((requestedTest W hx.up.up.up hc.up.up.up Slot.new.up.up Slot.new).and
        ((pullTest W hx.up.up.up.up hc.up.up.up.up hh.up.up.up.up Slot.new).and
          ((seedTest W ha.up.up.up.up.up hj.up.up.up.up.up Slot.new.up.up.up.up
            hc.up.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new).and
            (doubleEdge W hj.up.up.up.up.up Slot.new hz.up.up.up.up.up hr.up.up.up.up.up)).ex).ex).ex).ex).ex
end

theorem place_mem (W : Space M) (tm : t ∈ M) (em : e ∈ M) (vm : V ∈ M) (um : U ∈ M)
    (am : A ∈ M) (om : O ∈ M) (hm : H ∈ M) (bm : B₀ ∈ M) (rm : R ∈ M) :
    place M t e V U A O H B₀ R ∈ M := by
  have v := ((((two bm rm).cons hm).cons om).cons am).cons (W.prod tm tm)
  exact relation W (W.prod em vm) (W.prod (W.prod tm tm) um) v _
    (splitTest W Slot.new.up (fun w j C => TrimSlot M t A O H B₀ R j C w.1)
      (trimSlotTest W (t := t) (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up
        (parameter v 2).up.up.up.up (parameter v 3).up.up.up.up (parameter v 4).up.up.up.up
        (parameter v 5).up.up.up.up Slot.new.up Slot.new Slot.new.up.up))

theorem place_iff (W : Space M) (tm : t ∈ M) (em : e ∈ M) (vm : V ∈ M)
    (am : A ∈ M) (om : O ∈ M) (hm : H ∈ M) (km : K ∈ M)
    (b : IsFunc e Y B₀) (je : j ∈ e) (k : pair j K ∈ B₀) (c : C ∈ V)
    (m : z ∈ prod (prod t t) U) :
    pair (pair j C) z ∈ place M t e V U A O H B₀ R ↔
      pair (pair j (config M t A O H j K C)) z ∈ R := by
  have jm := W.down em je
  have cm := W.down vm c
  rw [place,rel_pair,and_iff_right (pair_mem_prod.mpr ⟨je,c⟩),and_iff_right m,split_iff,
    and_iff_right jm,and_iff_right cm]
  constructor
  · rintro ⟨K',_,l,_,_,rfl,_,_,rfl,_,_,rfl,_,_,rfl,q⟩
    rw [(b.2 j je).unique l k] at q
    exact q
  intro q
  exact ⟨_,km,k,_,Prefix.order_mem W cm om,rfl,_,guest_mem W tm cm km,rfl,
    _,pull_mem W (W.prod tm tm) cm hm,rfl,_,config_mem W tm am om hm jm km cm,rfl,q⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
end
