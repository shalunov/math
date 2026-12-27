import IU1772ResolveSup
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

section
variable {A : Type (u+1)} {c : Env M A}
    {u₁ u₂ u₃ u₄ u₅ u₆ u₇ : A → ZFSet.{u}} (W : Space M)
include W

def blockedTest (hc : Slot c u₁) (ho : Slot c u₂) (ht : Slot c u₃) (hr : Slot c u₄)
    (hq : Slot c u₅) : Test c (fun v => Blocked (u₁ v) (u₂ v) (u₃ v) (u₄ v) (u₅ v)) :=
  Test.someIn W ht (Test.every W hc.up
    ((Test.edge W Slot.new hq.up.up ho.up.up).imp
      (Test.every W ht.up.up ((Test.mem Slot.new.up.up Slot.new).imp
        (Test.edge W Slot.new Slot.new.up hr.up.up.up).not))))

def ladderTest (hc : Slot c u₁) (ho : Slot c u₂) (hr : Slot c u₃) (hz : Slot c u₄)
    (hq : Slot c u₅) : Test c (fun v => LadderBelow (u₁ v) (u₂ v) (u₃ v) (u₄ v) (u₅ v)) := by
  apply ((Test.someIn W hz (Test.eq Slot.new Slot.new)).and
    (Test.every W hz (Test.someIn W hz.up
      ((Test.mem Slot.new.up Slot.new).and
        (Test.someIn W hc.up.up ((Test.edge W hq.up.up.up Slot.new ho.up.up.up).and
          (Test.edge W Slot.new.up Slot.new hr.up.up.up))))))).iff_of
  intro w _
  exact and_congr ⟨fun ⟨x,k,_⟩ => ⟨x,k⟩,fun ⟨x,k⟩ => ⟨x,k,rfl⟩⟩ Iff.rfl

def resolveTest (hc : Slot c u₁) (ho : Slot c u₂) (ht : Slot c u₃) (hn : Slot c u₄)
    (hj : Slot c u₅) (hr : Slot c u₆) (hp : Slot c u₇) :
    Test c (fun v => Resolve M (u₁ v) (u₂ v) (u₃ v) (u₄ v) (u₅ v) (u₆ v) (u₇ v)) :=
  splitTest W hp (fun v q _ => Blocked (u₁ v) (u₂ v) (u₃ v) (u₆ v) q ∨
    ∃ z ∈ u₃ v, Traced M (u₄ v) (u₅ v) z (u₇ v) ∧ LadderBelow (u₁ v) (u₂ v) (u₆ v) z q)
    ((blockedTest W hc.up.up ho.up.up ht.up.up hr.up.up Slot.new.up).or
      (Test.someIn W ht.up.up ((traceTest W hn.up.up.up hj.up.up.up Slot.new hp.up.up.up).and
        (ladderTest W hc.up.up.up ho.up.up.up hr.up.up.up Slot.new Slot.new.up.up))))
end

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi

local notation "Top₀" => upper d₀ lbl
include lbl

local notation "T₀" => InternalForcing.carrier Top₀
local notation "O₀" => InternalForcing.orderCode Top₀
local notation "B₀'" => Caps M T₀ t

theorem generic_jump (h : Hyp M D L) {G : Set (P₀).Conditions} (gen : Generic P₀ G)
    (hj : j ∈ e) (rm : R ∈ M) :
    ∃ p ∈ G, ∃ q ∈ upperFilter P₀ Top₀ G, Blocked T₀ O₀ t R q.val ∨
      ∃ z ∈ t, Traced M n j z p.val ∧ LadderBelow T₀ O₀ R z q.val := by
  have W := d₀.space
  have v := ((((two (Top₀).carrier_mem (Top₀).order_mem).cons
    (W.down d₀.bound lbl.2.1)).cons (W.down d₀.bound lbl.1)).cons
    (W.down (W.down d₀.bound lbl.2.2.1) hj)).cons rm
  obtain ⟨A,am,ok⟩ := select W (P₀).carrier_mem v (resolveTest W (parameter v 4)
    (parameter v 5) (parameter v 3) (parameter v 2) (parameter v 1) (parameter v 0) input)
  have step (p : (P₀).Conditions) : ∃ q, (P₀).le q p ∧ q.val ∈ A := by
    obtain ⟨q,l,r⟩ := resolve_dense d₀ hi lbl h hj rm p
    exact ⟨q,l,(ok _).mpr ⟨q.property,r⟩⟩
  obtain ⟨p,gp,m⟩ := gen.meets am (fun _ k => ((ok _).mp k).1) step
  obtain ⟨q,b,e⟩ := top_part d₀ hi lbl p
  refine ⟨p,gp,q,⟨p,gp,b,e⟩,?_⟩
  have r := ((ok _).mp m).2
  unfold Resolve at r
  rw [e] at r
  rw [e]
  exact (split_iff.mp r).2.2

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
