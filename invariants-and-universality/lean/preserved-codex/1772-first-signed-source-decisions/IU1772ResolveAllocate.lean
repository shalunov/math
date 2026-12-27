import IU1772ResolveRecursion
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

def Avoid (I n X U f b g : ZFSet.{u}) :=
  ∀ j ∈ I, ∀ v ∈ n, ∀ w ∈ X, pair j (pair v w) ∈ f →
    ∀ x ∈ U, ∀ z ∈ b, pair x z ∈ g → z ∉ v

def Allocate (M n X U R i f y : ZFSet.{u}) :=
  split M y fun b g => (∃ a ∈ M, a = payload U R i ∧ Injects a b g) ∧ Avoid i n X U f b g

section
variable {A : Type (u+1)} {ctx : Env M A} {s l m d h r' v' u' : A → ZFSet.{u}} (W : Space M)
include W

def avoidTest (hi : Slot ctx s) (hn : Slot ctx l) (hX : Slot ctx m) (hu : Slot ctx d)
    (hf : Slot ctx h) (hb : Slot ctx r') (hg : Slot ctx v') :
    Test ctx (fun v => Avoid (s v) (l v) (m v) (d v) (h v) (r' v) (v' v)) :=
  Test.every W hi (Test.every W hn.up (Test.every W hX.up.up
    ((markTest W Slot.new.up.up Slot.new.up Slot.new hf.up.up.up).imp
      (Test.every W hu.up.up.up (Test.every W hb.up.up.up.up
        ((Test.edge W Slot.new.up Slot.new hg.up.up.up.up.up).imp
          (Test.mem Slot.new Slot.new.up.up.up).not))))))

def allocateTest (hn : Slot ctx l) (hX : Slot ctx m) (hu : Slot ctx d)
    (hR : Slot ctx s) (hi : Slot ctx h) (hf : Slot ctx r') (hy : Slot ctx v') :
    Test ctx (fun v => Allocate M (l v) (m v) (d v) (s v) (h v) (r' v) (v' v)) :=
  splitTest W hy (fun v b g => (∃ a ∈ M, a = payload (d v) (s v) (h v) ∧ Injects a b g) ∧
    Avoid (h v) (l v) (m v) (d v) (r' v) b g)
    (((payloadTest W hu.up.up.up hR.up.up.up hi.up.up.up Slot.new).and
      (Test.inj W Slot.new Slot.new.up.up Slot.new.up)).ex.and
      (avoidTest W hi.up.up hn.up.up hX.up.up hu.up.up hf.up.up Slot.new.up Slot.new))
end

theorem allocate_defined (W : Space M) (hi : I ∈ M) (hn : n ∈ M) (hx : X ∈ M)
    (hu : U ∈ M) (hr : R ∈ M) :
    Defined M I (prod n X) (Allocate M n X U R) := by
  intro Y hy
  have v := ((two hu hr).cons hx).cons hn
  exact relation W (W.prod hi hy) (W.prod hn hx) v _
    (splitTest W Slot.new.up (fun w i f => Allocate M n X U R i f w.1)
      (allocateTest W (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up
        (parameter v 2).up.up.up.up (parameter v 3).up.up.up.up Slot.new.up Slot.new Slot.new.up.up))

theorem bound_first (W : Space M) (hn : n ∈ M) (reg : Regular M n) (hi : I ∈ n)
    (hx : X ∈ M) (fm : f ∈ M) (fn : IsFunc I (prod n X) f) :
    ∃ k ∈ n, ∀ i ∈ I, ∀ v w, pair i (pair v w) ∈ f → v ∈ k := by
  let A := pairSep (fun i v => ∃ w ∈ X, pair i (pair v w) ∈ f) I n
  have m := two hx fm
  have am : A ∈ M := relation W (W.down hn hi) hn m _
    (Test.someIn W (parameter m 0).up.up
      (markTest W Slot.new.up.up Slot.new.up Slot.new (parameter m 1).up.up.up))
  have fn' : IsFunc I n A := by
    refine ⟨rel_sub,?_⟩
    intro i l
    obtain ⟨a,e,u⟩ := fn.2 i l
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (fn.1 e)).2
    refine ⟨v,rel_pair.mpr ⟨l,hv,_,hw,e⟩,?_⟩
    intro y ey
    obtain ⟨_,_,z,_,k⟩ := rel_pair.mp ey
    exact (pair_inj.mp (u _ k)).1
  by_contra! bad
  apply reg.2.2.2 _ hi
  refine ⟨_,am,fn',?_⟩
  intro y hy
  obtain ⟨i,l,v,w,e,out⟩ := bad y hy
  obtain ⟨v1,w1⟩ := pair_mem_prod.mp (pair_mem_prod.mp (fn.1 e)).2
  exact ⟨i,l,v,v1,rel_pair.mpr ⟨l,v1,_,w1,e⟩,
    (reg.1.1.2.2 y hy v v1).elim Or.inr (fun u => .inl (u.resolve_right out))⟩

theorem payload_mem' (W : Space M) (hu : U ∈ M) (hr : R ∈ M) (hi : i ∈ M) :
    payload U R i ∈ M := by
  have v := two hr hi
  exact sep_mem W hu v _ (Test.edge W (parameter v 1) input (parameter v 0))

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
