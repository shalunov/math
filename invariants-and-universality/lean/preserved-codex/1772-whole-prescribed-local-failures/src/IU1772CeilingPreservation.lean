import IU1772CeilingRegular
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


theorem small_cc (W : Space M) (cm : χ ∈ M) (hc : Initial M χ) (sm : SmallIn M χ P.carrier) :
    ChainCondition P χ := by
  obtain ⟨s,sc,_,b⟩ := sm
  intro f fm fn
  by_contra bad
  apply hc.2 _ sc
  refine compose_injections W cm P.carrier_mem (W.down cm sc) ⟨f,fm,fn,?_⟩ b
  intro i j x p q
  obtain ⟨ic,xc⟩ := pair_mem_prod.mp (fn.1 p)
  have jc := (pair_mem_prod.mp (fn.1 q)).1
  let a : P.Conditions := ⟨x,xc⟩
  have c : Compatible P a a := ⟨a,P.refl a,P.refl a⟩
  rcases hc.1.2.2 _ ic _ jc with l|l|l
  · exact (bad ⟨i,ic,j,jc,l,a,a,p,q,c⟩).elim
  · exact l
  exact (bad ⟨j,jc,i,ic,l,a,a,q,p,c⟩).elim

theorem regular_lift (B : GroundZF M) (W : Space M)
    {G : Set P.Conditions} (gen : Generic P G)
    (cm : χ ∈ M) (rc : Regular M χ) (tc : t ∈ χ) (nt : n ∈ t)
    (idx : Indexed M P.carrier) (sm : SmallIn M χ P.carrier) :
    Regular (extension P G) χ := by
  have cc := small_cc W cm rc.1 sm
  have b := bounds_of_cc W (high_index W cm rc tc nt) rc tc nt idx cc
  have sub := ground_subset_extension P (B.basic.checkFragment P) gen
  refine remains_regular W (generic_space B gen) cm (sub cm) rc tc nt b gen ?_
  intro X m
  obtain ⟨R,rm,_,r⟩ := reading P B gen (W.prod cm cm) m
  exact ⟨R,rm,r⟩

theorem common (am : a ∈ M) (ha : Infinite M a) (bm : b ∈ M) (hb : Infinite M b) :
    ∃ s ∈ M, Infinite M s ∧ a ⊆ s ∧ b ⊆ s := by
  rcases comparable ha.1.1 hb.1.1 with l|l
  · exact ⟨b,bm,hb,l,fun _ k => k⟩
  exact ⟨a,am,ha,fun _ k => k,l⟩

theorem high_bound (W : Space M) (H : Hyp M D L)
    (om : O ∈ M) (o : Digits O) (ol : O ⊆ L) (hx : Indexed M X) (hy : Indexed M Y) :
    ∃ χ ∈ M, L ∈ χ ∧ Infinite M χ ∧ Regular M χ ∧ SmallIn M χ X ∧ SmallIn M χ Y := by
  obtain ⟨_,a,am,ha,bx⟩ := hx
  obtain ⟨_,b,bm,hb,by'⟩ := hy
  obtain ⟨c,cm,hc,ac,bc⟩ := common am ha bm hb
  obtain ⟨s,sm,hs,ls,cs⟩ := common H.bound H.singular.1 cm hc
  obtain ⟨χ,m,l,j,r⟩ := high_regular W H om o sm hs (fun _ k => ls (ol k))
  have mem {x} (h : OrdinalSet x) (u : x ⊆ s) : x ∈ χ := by
    by_cases e : x = s
    · exact e.symm ▸ l
    exact j.1.1.1 _ l _ (ord_cut h hs.1.1 u e)
  exact ⟨χ,m,mem H.singular.1.1.1 ls,j,r,
    ⟨a,mem ha.1.1 (fun _ k => cs (ac k)),ha.1.1,bx⟩,
    ⟨b,mem hb.1.1 (fun _ k => cs (bc k)),hb.1.1,by'⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
