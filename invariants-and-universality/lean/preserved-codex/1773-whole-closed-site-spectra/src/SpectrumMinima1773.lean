import SpectrumUnions1773

/-! The direct cut-by-cut version, including the selected supremum criterion and actual simultaneous ordinary, forest, bipartite, and valency minima. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace ClosedSites.Model.Preparation
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Shared
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open scoped Classical
variable {M N D L V T E J X Y I A R H U K a b c i p r S : ZFSet.{u}} {δ : Ordinal.{u}}
variable {Q : InternalForcing M} {G : Set Q.Conditions}
variable {P : Input M D → InternalForcing M}

open Order

theorem partial_union_mem (W : Space M) (rm : r ∈ M) (o : OrdinalSet r)
    (hm : r ∩ J ∈ M) : ZFSet.sUnion (r ∩ J) ∈ M := by
  have v := two hm rm
  obtain ⟨B,bm,u⟩ := select W rm v (Test.someIn W (parameter v 0)
    (Test.mem input.up Slot.new))
  have e : ZFSet.sUnion (r ∩ J) = B := by
    ext x
    rw [u,ZFSet.mem_sUnion]
    refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    obtain ⟨y,m,xy⟩ := h
    exact o.1 _ (ZFSet.mem_inter.mp m).1 _ xy
  exact e.symm ▸ bm

def Unions (M D L V T : ZFSet.{u}) :=
  ∀ s : Input M D, ∀ p ∈ through D, Limit p →
    let r := cut L V p
    let q := r ∩ selected D L T s.val
    segment L V p ∈ M ∧ ZFSet.sUnion (segment L V p) = r ∧
    q ∈ M ∧ ZFSet.sUnion q ∈ M ∧
    (∀ y, y ∈ q ↔ ∃ j ∈ p, j ∈ s.val ∧ pair j y ∈ T) ∧
    (ZFSet.sUnion q = r ↔ Approaches s.val p)

theorem GroundData.unions (t : GroundData M D L V a b T E J X Y I A R H U K)
    (h : Hyp M D L) : Unions M D L V T := by
  intro s p hp pl r q
  obtain ⟨_,rm,sing,_⟩ := t.bounds p hp pl
  have d := t.data
  have pm := d.space.down (through_mem d.space h.index) hp
  have qm := selected_below_mem d.space rm (ground_table d s).selected.1
  have o := sing.1.1.1
  refine ⟨segment_mem d.space d.bound d.values pm,(cut_union d.ordinal _ _).symm,qm,
    partial_union_mem d.space rm o qm,jump_indices h.cf.1 d s p hp pl,?_⟩
  change ZFSet.sUnion (cut L V p ∩ selected D L T s.val) = cut L V p ↔ _
  rw [jump_union o]
  clear_value q r
  obtain ⟨δ,rfl⟩ := (show ∃ δ, D = ord δ from ⟨_,(rank_code h.cf.1).symm⟩)
  obtain ⟨i,rfl⟩ := through_iff.mp hp
  have W : Row M δ L V := ⟨d.space,d.dom,d.bound,d.ordinal,d.values,d.scale⟩
  exact (W.cofinal_iff (data_table d s) i (limit_code.mp pl)).trans
    (by rw [← approaches_iff,exact_sites])

def CutMinima (N D L V T S : ZFSet.{u}) :=
  ∃ one ∈ N, Relative.One one ∧ ∀ i : Set.Iic D.rank, IsSuccLimit i.val →
    let p := ord i.val
    let r := cut L V p
    let q := r ∩ selected D L T S
    (ZFSet.sUnion q = r ↔ Approaches S p) ∧
    (MoreThanOne N .valency r ↔ ZFSet.sUnion q = r) ∧
    ∃ u ∈ N, Next N r u ∧ StrongLimit N r ∧ PowerSize N r u ∧
      Minimum N .ordinary r one ∧ Minimum N .forest r one ∧
      Minimum N .bipartite r (if ZFSet.sUnion q = r then u else one) ∧
      Minimum N .valency r (if ZFSet.sUnion q = r then u else one)

theorem AtSelection.minima {Z : GroundZF M} {s : Input M D}
    (v : AtSelection Z D L V a b T E R s Q G) (o : OrdinalSet D)
    (un : Unions M D L V T) : CutMinima (extension Q G) D L V T s.val := by
  obtain ⟨_,_,_,_,_,⟨_,one,m,one',read⟩,_⟩ := v
  refine ⟨one,m,one',?_⟩
  intro i li p r q
  have hp : p ∈ through D := by
    have e : p ∈ through (ord D.rank) := through_iff.mpr ⟨i,rfl⟩
    rwa [rank_code o] at e
  obtain ⟨_,_,_,_,_,ue⟩ := un s _ hp (limit_code.mpr li)
  obtain ⟨_,sing,_,_,acc,u,um,next,strong,pow,ordinary,forest,bip,va,more⟩ := read i li
  have test : ZFSet.sUnion q = r ↔ i ∈ accumulation (atSites D s.val) :=
    (jump_union sing.1.1.1).trans acc
  refine ⟨ue,more.trans test.symm,u,um,next,strong,pow,ordinary,forest,?_⟩
  rw [if_congr test rfl rfl]
  exact ⟨bip,va⟩

end ClosedSites.Model.Preparation
end
