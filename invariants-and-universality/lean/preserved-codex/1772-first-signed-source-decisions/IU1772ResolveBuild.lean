import IU1772ResolveMerge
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

def Offers (C O R t p : ZFSet.{u}) :=
  ∀ q ∈ C, pair q p ∈ O → ∀ k ∈ t, ∃ r ∈ C, pair r q ∈ O ∧ ∃ y ∈ t, k ∈ y ∧ pair y r ∈ R

def LadderBelow (C O R z q : ZFSet.{u}) :=
  (∃ x, x ∈ z) ∧ ∀ x ∈ z, ∃ y ∈ z, x ∈ y ∧ ∃ v ∈ C, pair q v ∈ O ∧ pair y v ∈ R

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi

local notation "Top₀" => upper d₀ lbl
include lbl

local notation "T₀" => InternalForcing.carrier Top₀
local notation "O₀" => InternalForcing.orderCode Top₀
local notation "B₀'" => Caps M T₀ t

theorem jumps (h : Hyp M D L) (rt : Regular M t) (nt : n ∈ t)
    (rm : R ∈ M) (p : (Top₀).Conditions) (high : Offers T₀ O₀ R t p.val) :
    ∃ g ∈ M, Governed n (prod T₀ t) g (Jump M T₀ O₀ t B₀' R p.val) := by
  have W := d₀.space
  have ht := indexed_part W (base_index W h) d₀.ordinal lbl.2.1
  have hn := W.down ht.1 nt
  refine recursive W hn (rt.1.1.sub nt) (Indexed.product W h (top_index d₀ lbl h) ht)
    (jump_defined W hn ht.1 rm p.property) ?_
  intro I si g gm go
  have it := rt.1.1.1 _ nt _ si
  by_cases ne : ∃ j, j ∈ I
  case neg =>
    obtain ⟨q,k,l,y,m,_,e⟩ := high _ p.property ((Top₀).refl p) _ nt
    exact ⟨_,pair_mem_prod.mpr ⟨k,m⟩,
      split_iff.mpr ⟨W.down (Top₀).carrier_mem k,W.down ht.1 m,l,e,
        fun j hj => (ne ⟨j,hj⟩).elim⟩⟩
  obtain ⟨q,l,f,fm,fn,cover,_,_,_⟩ := jump_merge d₀ lbl h rt it ne p gm go
  obtain ⟨a,_,b,_,eq,_⟩ := mem_pairSep.mp q.property
  have cp : pair a b ∈ T₀ := eq ▸ q.property
  obtain ⟨am,bm,u⟩ := (top_iff d₀ lbl).mp cp
  obtain ⟨k,hk,bd⟩ := tier_bound W h ht rt am bm u
  obtain ⟨w,hw,bw⟩ := bounded_func rt it fm fn
  obtain ⟨x,hx,kx,wx⟩ : ∃ x ∈ t, (k = x ∨ k ∈ x) ∧ (w = x ∨ w ∈ x) := by
    rcases rt.1.1.2.2 _ hk _ hw with s|s|s
    · exact ⟨_,hw,.inr s,.inl rfl⟩
    · exact ⟨_,hw,.inl s,.inl rfl⟩
    exact ⟨_,hk,.inl rfl,.inr s⟩
  obtain ⟨r,rp,rl,y,yt,xy,yr⟩ := high _ q.property l _ hx
  have lim {v} (k : v = x ∨ v ∈ x) : v ∈ y :=
    k.elim (fun e => e.symm ▸ xy) (fun e => rt.1.1.2.1 _ yt _ xy _ e)
  refine ⟨_,pair_mem_prod.mpr ⟨rp,yt⟩,split_iff.mpr
    ⟨W.down (Top₀).carrier_mem rp,W.down ht.1 yt,
      (Top₀).trans (p := ⟨_,rp⟩) rl l,yr,?_⟩⟩
  intro j hj s sp z zt jg
  obtain ⟨sl,fj⟩ := cover j hj s z jg
  refine ⟨(Top₀).trans (p := ⟨_,rp⟩) (r := ⟨_,sp⟩) rl sl,?_,?_⟩
  · exact rt.1.1.2.1 _ yt _ (lim wx) _ (bw _ hj _ fj)
  apply (cap_read d₀ lbl ⟨_,sp⟩ yt).mpr
  intro i v pt
  unfold UpperPoint at pt
  have order := (rel_pair.mp sl).2.2
  rw [eq] at order
  obtain ⟨d,dm,e,em,se,b'⟩ := pt
  change s = pair d e at se
  rw [se] at order
  exact rt.1.1.2.1 _ yt _ (lim kx) _ (bd _ _ (((cmp_iff am bm dm em).mp order).2.1 b'))

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
