import IU1772ThinStationary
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

include B in
theorem prepared_rows (h : Hyp M D L) :
    ∃ W : Code P₀, ReadsTable P₀ (trimTable M (P₀).carrier n t e) W ∧
    ∀ G : Set (P₀).Conditions, Generic P₀ G →
      let Gu := upperFilter P₀ U₀ G
      let Nu := extension U₀ Gu
      let Np := extension P₀ G
      Generic U₀ Gu ∧ Regular Nu t ∧ Regular Np t ∧ OldClub Nu Np t ∧
      TrimRead P₀ G n t e (W.get G) ∧ LockedIntersections M n t e (W.get G) ∧
      TrueTrims Np n t e (W.get G) ∧
      ∀ j ∈ e, ∀ C ∈ Np, Club t C →
        ∃ z ∈ C, Cof M z n ∧ Cof Np z n ∧ pair j z ∈ W.get G := by
  have W := d₀.space
  have hn := W.down d₀.bound lbl.1
  have ht := W.down d₀.bound lbl.2.1
  have he := W.down d₀.bound lbl.2.2.1
  obtain ⟨Z,r⟩ := reify P₀ B (W.prod he ht)
    (trimTable_mem W (P₀).carrier_mem hn ht he) rel_sub
  refine ⟨Z,r,?_⟩
  intro G g Gu Nu Np
  have rd := trimTable_read W ht he g r
  obtain ⟨rt,c,k,tr⟩ := stationary d₀ hi lbl g B h rd
  obtain ⟨gu,_,ru,_⟩ := above d₀ hi lbl B h g rd
  refine ⟨gu,ru,rt,c,rd,?_,tr,?_⟩
  · exact old_intersections d₀ hi lbl g rd
  intro j hj C cm cl
  obtain ⟨z,l,a,p⟩ := k _ hj _ cm cl
  exact ⟨z,l,a,tr _ hj _ (cl.1 l) p,p⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
