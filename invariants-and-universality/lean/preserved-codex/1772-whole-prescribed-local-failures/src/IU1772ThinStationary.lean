import IU1772ThinFamily
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
local notation "U₀" => upper d₀ lbl
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "G₀" => upperFilter P₀ U₀ G
local notation "N₀" => extension U₀ G₀
variable (B : GroundZF M)

local notation "gu₀" => upper_generic d₀ hi lbl gen
local notation "Q₀" => quotient P₀ U₀ B gu₀
local notation "H₀" => residual P₀ U₀ B gu₀ G
local notation "ori" => original P₀ U₀ B gu₀

local notation "N₁" => extension P₀ G

theorem fiber_cc (h : Hyp M D L) :
    ChainCondition Q₀ t ∧ BoundedChoices Q₀ t := by
  have W := d₀.space
  have W' := generic_space B gu₀
  have sub := ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀
  have hn := indexed_part W (base_index W h) d₀.ordinal lbl.1
  have ht := indexed_part W (base_index W h) d₀.ordinal lbl.2.1
  obtain ⟨dn,reg,nt,_⟩ := d₀.true_labels hi lbl
  have rt := successor_regular W h hn reg dn hi ht nt
  have sh := no_short B ht.1 rt.1.1 (top_index d₀ lbl h) (top_closed d₀ lbl h hi) gu₀
  have tr := same_regular W' sub sh ht.1 rt
  have idx := high_index W' (sub ht.1) tr nt.1 dn
  have inf : Infinite N₀ t := by
    refine ⟨tr.1,?_⟩
    intro f
    obtain ⟨k,hk,l⟩ := f.2.1 ⟨n,nt.1,rfl⟩
    obtain ⟨s,m,e⟩ := larger W hn.1 nt.1 dn ht.1 rt hk
    rcases l.2.2 _ m with k|k
    · exact mem_asymm e k
    · subst s
      exact mem_asymm e e
  have idp := transfer_index W' sub idx inf (site_index d₀ hi h)
  have idq := Indexed.sub W' idp (Q₀).carrier_mem (fun _ k =>
    ((over_iff (P := P₀) (Q := U₀) (G := G₀)).mp k).1)
  have cc := strengthen_cc W' idx.1 idq (pad_fiber d₀ hi lbl gen B h)
    (padded_cc d₀ hi lbl gen B h sh)
  exact ⟨cc,bounds_of_cc W' idx tr nt.1 dn idq cc⟩

include B gen in
theorem thinning (h : Hyp M D L) : Regular N₁ t ∧ OldClub N₀ N₁ t := by
  have W := d₀.space
  have W' := generic_space B gu₀
  have Wp := generic_space B gen
  have sub := ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀
  have subp := ground_subset_extension P₀ (B.basic.checkFragment P₀) gen
  have hn := indexed_part W (base_index W h) d₀.ordinal lbl.1
  have ht := indexed_part W (base_index W h) d₀.ordinal lbl.2.1
  obtain ⟨dn,reg,nt,_⟩ := d₀.true_labels hi lbl
  have rt := successor_regular W h hn reg dn hi ht nt
  have sh := no_short B ht.1 rt.1.1 (top_index d₀ lbl h) (top_closed d₀ lbl h hi) gu₀
  have tr := same_regular W' sub sh ht.1 rt
  have rn := same_regular W' sub (fun _ h => sh _ (rt.1.1.1 _ nt.1 _ h)) hn.1 reg
  have cc := (fiber_cc d₀ hi lbl gen B h).2
  have gh := residual_generic d₀ hi lbl gen B
  have rd := presentation d₀ hi lbl gen B (W.prod ht.1 ht.1)
  exact ⟨remains_regular W' Wp (sub ht.1) (subp ht.1) tr nt.1 dn cc gh rd,
    club_transfer W' Wp (sub ht.1) (subp ht.1) tr nt.1 rn dn hi cc gh rd⟩

include B gen in
theorem stationary (h : Hyp M D L) (rd : TrimRead P₀ G n t e R) :
    Regular N₁ t ∧ OldClub N₀ N₁ t ∧ HitsClubs M N₁ n t e R ∧ TrueTrims N₁ n t e R := by
  obtain ⟨rt,c⟩ := thinning d₀ hi lbl gen B h
  obtain ⟨_,_,_,_,_,k,_,_,tr⟩ := above d₀ hi lbl B h gen rd
  exact ⟨rt,c,transfer_hits c k,tr⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
