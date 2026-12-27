import IU1772ResolveAllocate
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

theorem allocate (W : Space M) (H : Hyp M D L) (hm : I ∈ M) (ho : OrdinalSet I)
    (sub : I ⊆ n) (hn : Indexed M n) (reg : Regular M n) (hu : Indexed M U)
    (hr : R ∈ M) (sm : ∀ i ∈ I, SmallIn M n (payload U R i))
    (hx : Pow M (prod U n) X) :
    ∃ f ∈ M, Governed I (prod n X) f (Allocate M n X U R) := by
  have hy := Indexed.power W H (Indexed.product W H hu hn) hx
  refine recursive W hm ho (Indexed.product W H hn hy)
    (allocate_defined W hm hn.1 hx.1 hu.1 hr) ?_
  intro i hi f fm gov
  obtain ⟨k,hk,high⟩ := bound_first W hn.1 reg (sub hi) hx.1 fm gov.1
  obtain ⟨l,hl,_,map⟩ := sm _ hi
  obtain ⟨c,hc,_,inc⟩ := shift_interval W hn.1 reg hk hl
  have cm := W.down hn.1 hc
  have am := payload_mem' W hu.1 hr (W.down hm hi)
  obtain ⟨g,gm,G⟩ := compose_injections W am (W.down hn.1 hl)
    (diff_mem W cm (W.down hn.1 hk)) map inc
  have inside : g ⊆ prod U n := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (G.1.1 hz)
    exact pair_mem_prod.mpr ⟨(payload_iff.mp hx).1,reg.1.1.1 _ hc _ (mem_sdiff.mp hy).1⟩
  have same : Injects (payload U R i) c g := by
    refine ⟨⟨?_,G.1.2⟩,G.2⟩
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (G.1.1 hz)
    exact pair_mem_prod.mpr ⟨hx,(mem_sdiff.mp hy).1⟩
  refine ⟨_,pair_mem_prod.mpr ⟨hc,(hx.2 g).mpr ⟨gm,inside⟩⟩,
    split_iff.mpr ⟨cm,gm,⟨_,am,rfl,same⟩,?_⟩⟩
  intro j hj v _ w _ e x _ z _ gz zv
  exact (mem_sdiff.mp (pair_mem_prod.mp (G.1.1 gz)).2).2
    (reg.1.1.2.1 _ hk _ (high j hj v w e) _ zv)

theorem thin_relation (W : Space M) (ha : a ∈ M) (hb : Indexed M b) (hr : R ∈ M)
    (total : ∀ x ∈ a, ∃ y ∈ b, pair x y ∈ R)
    (inj : ∀ x y z, pair x z ∈ R → pair y z ∈ R → x = y) :
    Below M a b := by
  have h := inter_mem W hr (W.prod ha hb.1)
  obtain ⟨g,gm,one,sub,all⟩ := choose_relation W ha hb h
  refine ⟨_,inter_mem W gm (W.prod ha hb.1),⟨fun _ e => (mem_inter.mp e).2,?_⟩,
    fun x y z l r => inj x y z (mem_inter.mp (sub _ _ (mem_inter.mp l).1)).1
      (mem_inter.mp (sub _ _ (mem_inter.mp r).1)).1⟩
  intro x hx
  obtain ⟨y,hy,k⟩ := total _ hx
  obtain ⟨z,hz,l⟩ := all x hx y hy (mem_inter.mpr ⟨k,pair_mem_prod.mpr ⟨hx,hy⟩⟩)
  exact ⟨z,mem_inter.mpr ⟨l,pair_mem_prod.mpr ⟨hx,hz⟩⟩,fun _ e => one _ _ _ (mem_inter.mp e).1 l⟩

def collect (U I R : ZFSet.{u}) := ZFSet.sep (fun x => ∃ i ∈ I, pair i x ∈ R) U

theorem collect_iff : x ∈ collect U I R ↔ x ∈ U ∧ ∃ i ∈ I, pair i x ∈ R := mem_sep

theorem collect_mem (W : Space M) (hu : U ∈ M) (hi : I ∈ M) (hr : R ∈ M) :
    collect U I R ∈ M := by
  have v := two hi hr
  exact sep_mem W hu v _ (Test.someIn W (parameter v 0)
    (Test.edge W Slot.new input.up (parameter v 1).up))

def assembled (U I t n X f : ZFSet.{u}) :=
  pairSep (fun x y => ∃ i ∈ I, ∃ b ∈ n, ∃ g ∈ X,
    pair i (pair b g) ∈ f ∧ pair x y ∈ g) U t

theorem assembled_mem (W : Space M) (hu : U ∈ M) (hi : I ∈ M)
    (ht : t ∈ M) (hn : n ∈ M) (hx : X ∈ M) (hf : f ∈ M) :
    assembled U I t n X f ∈ M := by
  have v := ((two hx hf).cons hn).cons hi
  exact relation W hu ht v _ (Test.someIn W (parameter v 0).up.up
    (Test.someIn W (parameter v 1).up.up.up (Test.someIn W (parameter v 2).up.up.up.up
      ((markTest W Slot.new.up.up Slot.new.up Slot.new (parameter v 3).up.up.up.up.up).and
        (Test.edge W Slot.new.up.up.up.up Slot.new.up.up.up Slot.new)))))

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
