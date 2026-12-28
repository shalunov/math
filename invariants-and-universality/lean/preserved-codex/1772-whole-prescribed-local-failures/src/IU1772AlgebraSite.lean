import IU1772AlgebraClub
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "Np" => extension P₀ G
variable (B : GroundZF M)

include gen B lbl in
theorem arithmetic (H : Hyp M D L) (rt : Regular Np t) : Arithmetic Np n t := by
  have W := d₀.space
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) gen
  have hn := indexed_part W (base_index W H) d₀.ordinal lbl.1
  obtain ⟨dn,reg,nt,_⟩ := d₀.true_labels hi lbl
  have sp := no_short B hn.1 reg.1.1 (site_index d₀ hi H) (site_closed d₀ hi lbl H) gen
  have tm := W.down d₀.bound lbl.2.1
  exact ⟨(preparation_index d₀ hi lbl gen B H).1 hn,
    same_regular (generic_space B gen) sub sp hn.1 reg,⟨D,dn,i,hi⟩,
    lift_injection sub (square W H hn reg dn hi),sub tm,rt,nt.1,
    fun _ k => lift_injection sub (previous W tm nt k)⟩

include gen B lbl in
theorem station_hit (H : Hyp M D L) (rt : Regular Np t)
    (rows : HitsClubs M Np n t e Z₀) (read : TrueTrims Np n t e Z₀)
    (st : Stable Np χ) (tc : t ∈ χ) (um : sectionH Np χ ∈ Np)
    (rm : R ∈ Np) (ops : ∀ r ∈ R, Single r) (rb : Below Np R n)
    (am : A ∈ Np) (au : A ⊆ sectionH Np χ) (ab : Below Np A n) (je : j ∈ e) :
    ∃ z ∈ t, pair j z ∈ Z₀ ∧ Cof M z n ∧ Cof Np z n ∧
      ∃ Y ∈ sectionH Np χ, Y ⊆ sectionH Np χ ∧ Model (sectionH Np χ) R A Y ∧
        Below Np Y n ∧ (∀ x ∈ t, x ∈ z ↔ x ∈ Y) := by
  have h := arithmetic d₀ hi lbl gen B H rt
  have ot := st.1.1.1
  have tu : t ⊆ sectionH Np χ := fun _ k => st.2.2.1 (ot.1 _ tc _ k)
  obtain ⟨z,k,p,c,d,Y,m,s,f,b,u⟩ := hit (generic_space B gen) h um tu rm ops rb am au ab rows read je
  exact ⟨z,k,p,c,d,Y,st.2.2.2.1 Y m s ⟨n,ot.1 _ tc _ h.nt,h.reg.1.1,b⟩,s,f,b,u⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
end
