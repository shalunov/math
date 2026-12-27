import IU1772ResolveChoice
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

/- All clubs in the top extension, including new clubs from that
extension. No assumption that a club in the thinning extension
already contains one of these clubs. -/
def HitsClubs (M N n t e R : ZFSet.{u}) :=
  ∀ j ∈ e, ∀ C ∈ N, Club t C → ∃ z ∈ C, Cof M z n ∧ pair j z ∈ R

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi

local notation "Top₀" => upper d₀ lbl
include lbl

local notation "T₀" => InternalForcing.carrier Top₀
local notation "O₀" => InternalForcing.orderCode Top₀
local notation "B₀'" => Caps M T₀ t

theorem old_clubs (B : GroundZF M) (h : Hyp M D L)
    {G : Set (P₀).Conditions} (gen : Generic P₀ G) (read : TrimRead P₀ G n t e U) :
    HitsClubs M (extension Top₀ (upperFilter P₀ Top₀ G)) n t e U := by
  let Gt := upperFilter P₀ Top₀ G
  have gt := upper_generic d₀ hi lbl gen
  have ht := d₀.space.down d₀.bound lbl.2.1
  intro j hj C cm cl
  obtain ⟨σ,hm,_,rfl⟩ := (mem_extension Top₀ Gt _).mp cm
  obtain ⟨R,rm,_,tab⟩ := membership_table Top₀ B ht hm
  have holds (x) (hx : x ∈ t) :
      x ∈ val Top₀ Gt σ ↔ ∃ p ∈ Gt, pair x p.val ∈ R := by
    have k := checkName_mem Top₀ (B.basic.checkFragment Top₀) (d₀.space.down ht hx)
    have tr := ground_atomic_mem Top₀ B.basic gt k hm
    rw [val_checkName Top₀ _ gt.nonempty] at tr
    exact tr.trans (exists_congr fun p => and_congr_right fun _ => (tab _ hx p).symm)
  obtain ⟨p,gp,q,gq,m⟩ := generic_jump d₀ hi lbl h gen hj rm
  rcases m with ⟨k,kt,no⟩|⟨z,zt,⟨cz,l⟩,ne,lad⟩
  · obtain ⟨y,cy,ky⟩ := cl.2.1 _ kt
    have yt := cl.1 cy
    obtain ⟨v,gv,r⟩ := (holds _ yt).mp cy
    obtain ⟨s,_,sq,sv⟩ := gt.directed gq gv
    have a := (tab _ yt v).mp r
    exact (no _ s.property sq _ yt ky
      ((tab _ yt s).mpr (fun u us => a u ((Top₀).trans us sv)))).elim
  refine ⟨z,cl.2.2 _ zt ne ?_,cz,(read.2 _ hj _ zt).mpr ⟨cz,p,gp,l⟩⟩
  intro x xz
  obtain ⟨y,yz,xy,v,vm,qv,yv⟩ := lad _ xz
  have ot := (d₀.true_labels hi lbl).2.2.1.2.1.1
  exact ⟨_,yz,(holds _ (ot.1 _ zt _ yz)).mpr
    ⟨⟨_,vm⟩,gt.upward gq qv,yv⟩,xy⟩

theorem top_closed (h : Hyp M D L) (hd : i ∈ D) : ClosedAt Top₀ t := by
  have W := d₀.space
  have hn := indexed_part W (base_index W h) d₀.ordinal lbl.1
  have ht := indexed_part W (base_index W h) d₀.ordinal lbl.2.1
  obtain ⟨dn,reg,nt,_⟩ := d₀.true_labels hd lbl
  have rt := successor_regular W h hn reg dn hd ht nt
  intro I it v enc cmp
  obtain ⟨p,k,_⟩ := top_merge d₀ lbl h rt it v enc cmp
  exact ⟨p,k⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
