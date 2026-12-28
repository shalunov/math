import IU1772UniformityGround
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

include lbl B in
theorem uniform_height (h : Hyp M D L) (z : CollectionZF M)
    (k : K ∈ books M (raw M (A₀).carrier n t e) t) (Z : Code P₀)
    (rd : ∀ G : Set (P₀).Conditions, Generic P₀ G → TrimRead P₀ G n t e (Z.get G)) :
    ∃ χ ∈ M, L ∈ χ ∧ Regular M χ ∧ Indexed M χ ∧ ∃ J : Code P₀,
      ∀ G : Set (P₀).Conditions, Generic P₀ G →
        let Np := extension P₀ G
        J.get G = sectionH Np χ ∧ Stable Np χ ∧ Indexed Np (sectionH Np χ) ∧
        Tables Np (sectionH Np χ) ∧
        Hulls.Contains (sectionH Np χ) (parameters (e := e) d₀ hi hn ht hy K (Z.get G)) := by
  have W := d₀.space
  obtain ⟨dn,rn,nt,_⟩ := d₀.true_labels hi lbl
  have high : High n n := fun _ l => larger W d₀.dom dn hi hn rn l
  obtain ⟨O,om,o,on'⟩ := digits W hn rn.1.1 high dn
  have ol : O ⊆ L := fun _ m => d₀.ordinal.1 _ lbl.1 _ (on' m)
  obtain ⟨U,iu,ut,p,b⟩ := bounds d₀ hi lbl B hn ht hy h k Z rd
  have ip := site_index d₀ hi h
  obtain ⟨χ,cm,a⟩ := ample W h o om ol ip iu
  have ic := self_index W cm a.2.1
  obtain ⟨_,_,_,_,J,name⟩ := uniform_section B z P₀ cm a.2.1.1.1
  refine ⟨χ,cm,a.1,a.2.2.1,ic,J,?_⟩
  intro G g Np
  have W' := generic_space B g
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
  obtain ⟨tr,up⟩ := preparation_index d₀ hi lbl g B h
  obtain ⟨st,u⟩ := shared_height B W h g ip tr up om o ol cm lbl.2.1 nt.1 a iu.1 ut
  have eq := (name G g).1
  have m : sectionH Np χ ∈ Np := eq ▸ J.mem G
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,f⟩ := criterion W h B g tr up ic a.2.1.1.1
    (fun _ l => uniform_tables W' (sub om) o l)
  obtain ⟨_,i,tb⟩ := f m
  refine ⟨eq,st,i,tb,(contains d₀ hi hn ht hy K _).mpr ⟨fun _ q => u (b G g q),?_⟩⟩
  have s : Z.get G ⊆ U := fun _ q => p ((rd _ g).1 q)
  obtain ⟨d,l,v,j⟩ := a.2.2.2.2.1
  exact st.2.2.2.1 _ (Z.mem G) (fun _ q => u (s q))
    (small_sub W' (sub cm) ⟨d,l,v,lift_injection sub j⟩ (Z.mem G) s)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
end
