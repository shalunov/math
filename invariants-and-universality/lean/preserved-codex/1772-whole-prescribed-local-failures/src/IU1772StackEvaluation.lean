import IU1772StackUnique
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (b₀ : Bank M D U A R) (jm : j ∈ M) (inc : j ⊆ D) (B : GroundZF M)
    {G : Set b₀.forcing.Conditions}
local notation "Q₀" => Bank.left b₀ jm inc
local notation "Gq" => Bank.project b₀ jm inc '' G
local notation "Fg" => filterSet (Bank.forcing b₀) G
include B in
theorem evaluate_at (g : Generic b₀.forcing G) (nm : n ∈ M)
    (m : y ∩ n ∈ extension Q₀ Gq) :
    ∃ K ∈ M, K ⊆ prod n (Q₀).carrier ∧ Evidence (extension b₀.forcing G) U Fg n j K y := by
  obtain ⟨K,km,k,p⟩ := reading Q₀ B (b₀.project_generic jm inc g) nm m
  have sub := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  refine ⟨K,km,k,?_⟩
  intro x xn
  have v := (p x xn)
  rw [mem_inter,and_iff_left xn] at v
  rw [v]
  constructor
  · rintro ⟨_,⟨q,u,rfl⟩,e⟩
    exact ⟨_,(mem_filterSet b₀.forcing G q).mpr u,_,sub (b₀.space.down (Q₀).carrier_mem
      (b₀.project jm inc q).property),rfl,e⟩
  rintro ⟨p,u,q,_,rfl,e⟩
  rw [filterSet,mem_range] at u
  obtain ⟨z,rfl⟩ := u
  exact ⟨_,⟨z.val,z.property,rfl⟩,e⟩

include B in
theorem bit_at (g : Generic b₀.forcing G) (nm : n ∈ M)
    (m : y ∩ n ∈ extension Q₀ Gq)
    (k : i ∈ H) (v : IsFunc D L V) (w : pair i n ∈ V) (st : Step i j)
    (d : Directory M V U A r H Z) :
    ∃ a ∈ r, Bit (extension b₀.forcing G) V U Z Fg y i a := by
  have W := b₀.space
  have sub := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  obtain ⟨f,fm,⟨j',jm',s,n',_,l,C,cm,c,X,xm,p,t⟩,z⟩ := d.2 _ k
  have je := (step_one s).trans (step_one st).symm
  subst j'
  have e := (v.2 _ (inc st.1)).unique l w
  subst n'
  have ce := (read_carrier W cm).mp c
  subst C
  obtain ⟨K,km,b,u⟩ := evaluate_at b₀ jm inc B g nm m
  have kx := ((read_tables W xm).mp p).2 K
  obtain ⟨a,h,_⟩ := t.1.2 _ (kx.mpr ⟨km,b⟩)
  exact ⟨a,(pair_mem_prod.mp (t.1.1 h)).2,n,sub nm,w,j,sub jm,st,f,sub fm,(z f).mpr rfl,
    K,sub km,h,u⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
end
