import IU1772ResolveProjection
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

/- A ground relation bounding every incidence of one upper condition. -/
def Caps (M C t : ZFSet.{u}) := pairSep (fun p y =>
  split M p fun a f => ∀ j ∈ a, ∀ x ∈ t, pair j x ∈ f → x ∈ y) C t

theorem caps_mem (W : Space M) (hc : C ∈ M) (ht : t ∈ M) : Caps M C t ∈ M := by
  have v := two ht hc
  exact relation W hc ht v _ (splitTest W Slot.new.up
    (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) a f =>
      ∀ j ∈ a, ∀ x ∈ t, pair j x ∈ f → x ∈ w.1)
    (Test.every W Slot.new.up (Test.every W (parameter v 0).up.up.up.up.up
      ((Test.edge W Slot.new.up Slot.new Slot.new.up.up).imp (Test.mem Slot.new Slot.new.up.up.up.up)))))

def Jump (M C O t B R p i g r : ZFSet.{u}) :=
  split M r fun q y => pair q p ∈ O ∧ pair y q ∈ R ∧
    ∀ j ∈ i, ∀ a ∈ C, ∀ x ∈ t, pair j (pair a x) ∈ g →
      pair q a ∈ O ∧ x ∈ y ∧ pair a y ∈ B

section
variable {A : Type (u+1)} {c : Env M A}
    {u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ : A → ZFSet.{u}} (W : Space M)
include W

def jumpTest (hc : Slot c u₁) (ho : Slot c u₂) (ht : Slot c u₃) (hb : Slot c u₄)
    (hr : Slot c u₅) (hp : Slot c u₆) (hi : Slot c u₇) (hg : Slot c u₈) (hs : Slot c u₉) :
    Test c (fun v => Jump M (u₁ v) (u₂ v) (u₃ v) (u₄ v) (u₅ v) (u₆ v) (u₇ v) (u₈ v) (u₉ v)) :=
  splitTest W hs (fun v q y => pair q (u₆ v) ∈ u₂ v ∧ pair y q ∈ u₅ v ∧
    ∀ j ∈ u₇ v, ∀ a ∈ u₁ v, ∀ x ∈ u₃ v, pair j (pair a x) ∈ u₈ v →
      pair q a ∈ u₂ v ∧ x ∈ y ∧ pair a y ∈ u₄ v)
    ((Test.edge W Slot.new.up hp.up.up ho.up.up).and
      ((Test.edge W Slot.new Slot.new.up hr.up.up).and
        (Test.every W hi.up.up (Test.every W hc.up.up.up (Test.every W ht.up.up.up.up
          ((markTest W Slot.new.up.up Slot.new.up Slot.new hg.up.up.up.up.up).imp
            ((Test.edge W Slot.new.up.up.up.up Slot.new.up ho.up.up.up.up.up).and
              ((Test.mem Slot.new Slot.new.up.up.up).and
                (Test.edge W Slot.new.up Slot.new.up.up.up hb.up.up.up.up.up)))))))))
end

theorem jump_defined (W : Space M) (hm : I ∈ M) (ht : t ∈ M) (hr : R ∈ M)
    (hp : p ∈ P.carrier) :
    Defined M I (prod P.carrier t)
      (Jump M P.carrier P.orderCode t (Caps M P.carrier t) R p) := by
  intro X hx
  have v := ((((two P.carrier_mem P.order_mem).cons ht).cons
    (caps_mem W P.carrier_mem ht)).cons hr).cons (W.down P.carrier_mem hp)
  exact relation W (W.prod hm hx) (W.prod P.carrier_mem ht) v _
    (splitTest W Slot.new.up
      (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i g =>
        Jump M P.carrier P.orderCode t (Caps M P.carrier t) R p i g w.1)
      (jumpTest W (parameter v 4).up.up.up.up (parameter v 5).up.up.up.up
        (parameter v 3).up.up.up.up (parameter v 2).up.up.up.up
        (parameter v 1).up.up.up.up (parameter v 0).up.up.up.up
        Slot.new.up Slot.new Slot.new.up.up))

theorem encoded_fn (W : Space M) (hm : I ∈ M) (ht : t ∈ M)
    {v : El I → ZFSet.{u}} (ev : Encoded M v) (vt : ∀ j, v j ∈ t) :
    ∃ f ∈ M, IsFunc I t f ∧ ∀ j : El I, pair j.val (v j) ∈ f := by
  obtain ⟨g,gm,h⟩ := ev
  have k (j : El I) : pair j.val (v j) ∈ part I t g :=
    part_pair.mpr ⟨(h j _).mpr rfl,j.property,vt j⟩
  refine ⟨_,inter_mem W gm (W.prod hm ht),⟨fun _ l => (mem_inter.mp l).2,?_⟩,k⟩
  intro j hj
  exact ⟨_,k ⟨j,hj⟩,fun _ l => (h ⟨j,hj⟩ _).mp (part_pair.mp l).1⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
