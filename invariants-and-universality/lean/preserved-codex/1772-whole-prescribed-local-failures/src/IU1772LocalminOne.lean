import IU1772LocalminTrans
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Localmin
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem single (h : Relative.One u) (i : x ∈ u) (j : y ∈ u) : x = y := by
  obtain ⟨a,_,k,_,_,s⟩ := h
  have r {x} (i : x ∈ u) : x = a := (s _ i).resolve_left (fun g => k ⟨_,g,rfl⟩)
  exact (r i).trans (r j).symm

theorem one_inj (h : Relative.One u) (a : i ∈ I) :
    Injects u I (prod u {i}) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z e
    obtain ⟨x,l,y,r,rfl⟩ := mem_prod.mp e
    exact pair_mem_prod.mpr ⟨l,(mem_singleton.mp r).symm ▸ a⟩
  · intro x l
    exact ⟨i,pair_mem_prod.mpr ⟨l,mem_singleton.mpr rfl⟩,
      fun _ r => mem_singleton.mp (pair_mem_prod.mp r).2⟩
  exact fun _ _ _ p q => single h (pair_mem_prod.mp p).1 (pair_mem_prod.mp q).1

theorem one_eq (W : Space N) (um : u ∈ N) (h : Relative.One u) : EqualSize N u u := by
  obtain ⟨x,k,_⟩ := id h
  refine ⟨_,W.prod um (singleton_mem W (W.down um k)),one_inj h k,?_⟩
  exact fun _ p => ⟨_,k,pair_mem_prod.mpr ⟨k,mem_singleton.mpr (single h p k)⟩⟩

theorem minimum_one (W : Space N) (tm : t ∈ N) (hm : H ∈ N) (um : u ∈ N)
    (h : Relative.One u) (s : Universal N t H) : Minimum N .unrestricted t u := by
  obtain ⟨x,k,_⟩ := id h
  let C := ({pair t H} : ZFSet.{u})
  have m := W.pairing tm hm
  have cm := singleton_mem W m
  have b := identity_below W tm (show t ⊆ t from fun _ l => l)
  have y : At N (prod u C) x t H :=
    ⟨_,m,rfl,pair_mem_prod.mpr ⟨k,mem_singleton.mpr rfl⟩⟩
  constructor
  · refine ⟨u,um,prod u C,W.prod um cm,one_eq W um h,⟨⟨C,cm,fun _ p => p,?_⟩,?_⟩,?_⟩
    · intro j l
      exact ⟨_,pair_mem_prod.mpr ⟨l,mem_singleton.mpr rfl⟩,
        fun _ r => mem_singleton.mp (pair_mem_prod.mp r).2⟩
    · intro j l
      rw [single h l k]
      exact ⟨_,tm,_,hm,y,s.1,b⟩
    intro X xm D dm a
    obtain ⟨p,pm,l⟩ := arbitrary W tm s xm dm a
    exact ⟨x,k,t,tm,H,hm,p,pm,y,l⟩
  intro I im F _ w
  obtain ⟨i,a,_⟩ := w.2 _ tm _ hm (show BoundedGraph N t t H from ⟨s.1,b⟩)
  exact ⟨_,W.prod um (singleton_mem W (W.down im a)),one_inj h a⟩

theorem unit : Relative.One ({∅} : ZFSet.{u}) :=
  ⟨_,mem_singleton.mpr rfl,fun ⟨x,h,_⟩ => notMem_empty x h,mem_singleton.mpr rfl,
    fun x h => (notMem_empty x h).elim,fun _ h => .inr (mem_singleton.mp h)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Localmin
end
