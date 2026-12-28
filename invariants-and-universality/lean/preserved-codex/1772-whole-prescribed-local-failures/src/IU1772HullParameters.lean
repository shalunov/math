import IU1772HullBound
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
open IUActualGroundForcing ZFSet Thin Spines
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "N₁" => extension P₀ G
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

include lbl gen B in
theorem preparation_index (h : Hyp M D L) :
    AllIndexed M N₁ ∧ PowerStep M N₁ := by
  have W := generic_space B gen
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) gen
  obtain ⟨dn,_,nt,_⟩ := d₀.true_labels hi lbl
  have rt := (thinning d₀ hi lbl gen B h).1
  have tm := sub (d₀.space.down d₀.bound lbl.2.1)
  have it := high_index W tm rt nt.1 dn
  have inf : Infinite N₁ t := by
    refine ⟨rt.1,?_⟩
    intro fin
    obtain ⟨k,hk,l⟩ := fin.2.1 ⟨n,nt.1,rfl⟩
    obtain ⟨s,m,e⟩ := larger W (W.down tm nt.1) nt.1 dn tm rt hk
    rcases l.2.2 _ m with k|k
    · exact mem_asymm e k
    · subst s
      exact mem_asymm e e
  have tr : AllIndexed M N₁ := fun w => transfer_index W sub it inf w
  exact ⟨tr,fun u p => index_power B h (site_index d₀ hi h) gen tr u p⟩

include lbl gen B in
theorem reaches_site (h : Hyp M D L) : Reaches M N₁ L (P₀).carrier := by
  have W := generic_space B gen
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) gen
  have up : PowerStep M N₁ := (preparation_index d₀ hi lbl gen B h).2
  have l := reaches_base W sub up d₀.bound
  have a := Reaches.power W up l (sub d₀.supports.1)
    (fun _ k => ((d₀.supports.2 _).mp k).2)
  have b := Reaches.power W up (Reaches.product W up l l) (sub d₀.incidences.1)
    (fun _ k => ((d₀.incidences.2 _).mp k).2)
  have r := Reaches.product W up a b
  exact Reaches.subset W up (Reaches.product W up r r) (sub (P₀).carrier_mem)
    (fun _ k => (fiber_iff.mp k).1)

include lbl gen B in
theorem reaches_first (h : Hyp M D L) : Reaches M N₁ L (Q₀).carrier := by
  have W := generic_space B gen
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) gen
  have up : PowerStep M N₁ := (preparation_index d₀ hi lbl gen B h).2
  have r : Reaches M N₁ L t := at_base lbl.2.1
  have a := reaches_short W up sub d₀.space hn ht r
  have b := Reaches.power W up (Reaches.product W up r r) (sub hy.1)
    (fun _ k => ((hy.2 _).mp k).2)
  exact Reaches.subset W up (Reaches.product W up a b) (sub (Q₀).carrier_mem)
    (show first M n t Y' ⊆ prod (Short M n t) Y' from rel_sub)

def parameters (K R : ZFSet.{u}) : List ZFSet.{u} :=
  [n,t,e,(P₀).carrier,(P₀).orderCode,(Q₀).carrier,(Q₀).orderCode,
    (A₀).carrier,(A₀).orderCode,K,request M t (A₀).carrier K,host M t (A₀).carrier,
    trimTable M (P₀).carrier n t e,R]

end MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
end
