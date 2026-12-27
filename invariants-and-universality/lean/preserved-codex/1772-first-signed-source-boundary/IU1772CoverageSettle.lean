import IU1772CoverageStep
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

/-! A ground test for a simultaneous decision about a fixed old support.
All quantified conditions belong to the order before the signed successor. -/
section
variable {A : Type (u+1)} {ctx : Env M A} {s l m d h r' v' u' : A → ZFSet.{u}} (W : Space M)
include W

def markTest (hj : Slot ctx d) (hy : Slot ctx l) (hw : Slot ctx m) (hg : Slot ctx s) :
    Test ctx (fun v => pair (d v) (pair (l v) (m v)) ∈ s v) := by
  apply ((Test.pairIs W hy.up hw.up Slot.new).and (Test.edge W hj.up Slot.new hg.up)).ex.iff_of
  intro v hv
  exact ⟨fun ⟨b,_,e,k⟩ => by dsimp only at e k; subst b; exact k,
    fun k => ⟨_,W.pairing (hy.inside hv) (hw.inside hv),rfl,k⟩⟩

def decideTest (hc : Slot ctx s) (ho : Slot ctx l) (hf : Slot ctx m) (hp : Slot ctx d)
    (hx : Slot ctx h) (hy : Slot ctx r') :
    Test ctx (fun v => Decided (s v) (l v) (m v) (pair (h v) (r' v)) (d v)) := by
  apply ((Test.pairIs W hx.up hy.up Slot.new).and
    ((hitTest W hc.up ho.up hf.up Slot.new hp.up).or
      (negTest W hc.up ho.up hf.up Slot.new hp.up))).ex.iff_of
  intro v hv
  exact ⟨fun ⟨b,_,e,k⟩ => by dsimp only at e k; subst b; exact k,
    fun k => ⟨_,W.pairing (hx.inside hv) (hy.inside hv),rfl,k⟩⟩

def decidesTest (hc : Slot ctx s) (ho : Slot ctx l) (hf : Slot ctx m) (ht : Slot ctx d)
    (hj : Slot ctx h) (hx : Slot ctx r') (hp : Slot ctx v') (hg : Slot ctx u') :
    Test ctx (fun v => Decides (s v) (l v) (m v) (d v) (h v) (r' v) (v' v) (u' v)) :=
  Test.every W ht (Test.every W ht.up
    ((markTest W hj.up.up Slot.new.up Slot.new hg.up.up).imp
      (decideTest W hc.up.up ho.up.up hf.up.up hp.up.up hx.up.up Slot.new.up)))

def coversTest (hb : Slot ctx l) (ht : Slot ctx d) (hj : Slot ctx h) (hg : Slot ctx u')
    (ha : Slot ctx m) :
    Test ctx (fun v => ∀ y ∈ l v, ∀ w ∈ d v, pair (h v) (pair y w) ∈ u' v → w ∈ m v) :=
  Test.every W hb (Test.every W ht.up
    ((markTest W hj.up.up Slot.new.up Slot.new hg.up.up).imp (Test.mem Slot.new ha.up.up)))
end

def Settled (M C O F t j x g v : ZFSet.{u}) :=
  (split M v fun _ b => split M b fun a _ => ContainsTargets t j g a) ∧
  Decides C O F t j x v g

def settlements (M C O F t j g : ZFSet.{u}) :=
  pairSep (Settled M C O F t j · g ·) t C

theorem settlements_mem (W : Space M) (hc : C ∈ M) (ho : O ∈ M) (hf : F ∈ M)
    (ht : t ∈ M) (hj : j ∈ M) (hg : g ∈ M) :
    settlements M C O F t j g ∈ M := by
  have v := (((((two hg (insert_mem W ht ht)).cons hj).cons ht).cons hf).cons ho).cons hc
  refine relation W ht hc v _ (Test.and ?_
    (decidesTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up
      (parameter v 3).up.up (parameter v 4).up.up Slot.new.up Slot.new (parameter v 5).up.up))
  exact splitTest W Slot.new (fun _ _ b => split M b fun a _ => ContainsTargets t j g a)
    (splitTest W Slot.new (fun _ a _ => ContainsTargets t j g a)
      (coversTest W (parameter v 6).up.up.up.up.up.up (parameter v 3).up.up.up.up.up.up
        (parameter v 4).up.up.up.up.up.up (parameter v 5).up.up.up.up.up.up Slot.new.up))

variable (W : Space M) (P : InternalForcing M) (hn : n ∈ M) (ht : t ∈ M)
    (hy : Pow M (prod t t) Y) (hk : K ∈ M) (hv : V ∈ M)
local notation "Q₀" => firstOrder W hn ht hy
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
local notation "F₀" => request M t C₀ K
local notation "H₀" => host M t C₀
local notation "U₀" => lifted W P Q₀ n t V
local notation "s₀" => stageInput W P Q₀ hn ht hk hv

theorem settled_iff (m : pair p (pair a f) ∈ C₀) :
    Settled M C₀ O₀ F₀ t ∅ x g (pair p (pair a f)) ↔
    ContainsTargets t ∅ g a ∧ Decides C₀ O₀ F₀ t ∅ x (pair p (pair a f)) g := by
  obtain ⟨hp,hf⟩ := pair_mem_prod.mp m
  obtain ⟨_,am,_,fm,_⟩ := (first_iff hy).mp hf
  have pm := W.down P.carrier_mem hp
  rw [Settled,split_iff,split_iff,and_iff_right pm,and_iff_right (W.pairing am fm),
    and_iff_right am,and_iff_right fm]

end MixedBV.Ground.Relative.Native.Signed
end
