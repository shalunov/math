import IU1772AdmissibleHeightTest
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Admissible
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

local notation "A₁" => fixed (e := e) d₀ hi hn ht hy ∅
local notation "H₀" => host M t (InternalForcing.carrier A₀)
local notation "Ψ" => Placement.enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e
local notation "R₀" => trimTable M (InternalForcing.carrier P₀) n t e
local notation "H₁" => Ample M L (InternalForcing.carrier P₀) (prod e t) (bundle A₁)

include lbl B in
theorem station_domain (h : Hyp M D L) (z : CollectionZF M) (om : O ∈ M) (o : Digits O)
    (ol : O ⊆ L) (cm : χ ∈ M) (a : H₁ χ)
    (Z : Code P₀) (rd : ReadsTable P₀ R₀ Z) {G : Set (P₀).Conditions} (g : Generic P₀ G) :
    let Np := extension P₀ G
    let U := sectionH Np χ
    Stable Np χ ∧ Indexed Np U ∧ Tables Np U ∧ filterSet P₀ G ∈ U ∧
      Hulls.Contains U (parameters (e := e) d₀ hi hn ht hy ∅ (Z.get G)) := by
  intro Np U
  have W := d₀.space
  have ip := site_index d₀ hi h
  have ic := self_index W cm a.2.1
  have nt := (d₀.true_labels hi lbl).2.2.1
  have em := W.down h.bound lbl.2.2.1
  have V₀ := generic_space B g
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
  obtain ⟨tr,up⟩ := preparation_index d₀ hi lbl g B h
  obtain ⟨D₀,id₀,ut,p,b⟩ := bounds d₀ hi lbl B hn ht hy h (empty_book W ht) Z
    (fun _ q => trimTable_read W ht em q rd)
  obtain ⟨Y₀,ym,⟨yt,py,by'⟩,k⟩ := enclose a id₀ ⟨ut,p,b G g⟩
  obtain ⟨st,u⟩ := shared_height B W h g ip tr up om o ol cm lbl.2.1 nt.1 k ym yt
  obtain ⟨_,_,_,_,N₀,name⟩ := uniform_section B z P₀ cm a.2.1.1.1
  have m : sectionH (extension P₀ G) χ ∈ Np := by rw [← (name G g).1]; exact N₀.mem G
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,f⟩ := criterion W h B g tr up ic a.2.1.1.1
    (fun _ l => uniform_tables V₀ (sub om) o l)
  obtain ⟨_,ix,tb⟩ := f m
  have c : (P₀).carrier ∈ U := by
    apply u
    apply by'
    rw [bundled]
    exact .tail _ (.tail _ (.tail _ (.head _)))
  refine ⟨st,ix,tb,?_,(contains d₀ hi hn ht hy ∅ _).mpr ⟨fun _ l => u (by' l),?_⟩⟩
  · have gf := filterSet_mem_extension P₀ (B.basic.checkFragment P₀) g
    have sf : filterSet P₀ G ⊆ (P₀).carrier := by
      intro x v
      obtain ⟨q,rfl⟩ := mem_range.mp v
      exact q.val.property
    obtain ⟨d,l,v,j⟩ := a.2.2.2.1
    exact st.2.2.2.1 _ gf (fun _ q => st.2.1 _ c (sf q))
      (small_sub V₀ (sub cm) ⟨d,l,v,lift_injection sub j⟩ gf sf)
  have s : Z.get G ⊆ Y₀ := fun _ l => py ((trimTable_read W ht em g rd).1 l)
  obtain ⟨d,l,v,j⟩ := k.2.2.2.2.1
  exact st.2.2.2.1 _ (Z.mem G) (fun _ q => u (s q))
    (small_sub V₀ (sub cm) ⟨d,l,v,lift_injection sub j⟩ (Z.mem G) s)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Admissible
end
