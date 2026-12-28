import IU1772GapsAgreement
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (b₀ : Bank M D U A R) (hi : i ∈ D) (hm : H ∈ M) (hs : H ⊆ D)
local notation "P₀" => Bank.forcing b₀
local notation "Q₀" => Bank.left b₀ hm hs
local notation "h₀" => Bank.project b₀ hm hs
theorem last_groups (last : ∀ j ∈ D, j ≠ i → j ∈ H)
    (c : Capacity M n t e) (s : Fits M t (Q₀).carrier) (g : Groups (b₀.site hi) t e) :
    Groups P₀ t e := by
  intro v ev m
  have W := b₀.space
  let p (j : El e) : (P₀).Conditions := ⟨_,m j⟩
  have u := encoded_coordinate b₀ hi c.upper.tm p ev
  have a := g _ u (fun j => (b₀.read hi (p j)).property)
  have k := encoded_head b₀ hm hs c.upper.tm p ev
  have l := equal_scheme W c s k (fun j => (h₀ (p j)).property)
  exact consequence (a.combine W c l) (fun j r x => same_head b₀ hi hm hs last (p j) (p r) x.2 x.1)

variable (d₀ : Data M D L V T E J X Y) (om : O ∈ M) (o : Digits O)
local notation "φ" => StationCode.code (Data.space d₀) om o
local notation "Allowed" => Data.choices M D L V T E X Y
local notation "Ord₀" => Data.ordering M D L V T E X Y
local notation "Res" => reservoir X Y
local notation "Fam" => Family (Data.space d₀) φ (D \ S) L V T E Res Allowed Ord₀ O A
local notation "Pool" => SiteFamily.pool X Y Ξ
local notation "V₁" => rangeSet D Res Pool
local notation "Y₁" => domain M D Res Allowed S F Pool
local notation "Z₁" => order M D Res Ord₀ S F Pool
variable (lbl : Labels L V T E i n t e)
include hi lbl in
theorem inclusive_cc (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    (sm : insert i i ∈ M) (inc : insert i i ⊆ D) :
    ChainCondition (b₀.left sm inc) e := by
  have W := d₀.space
  obtain ⟨dn,rn,nt,te⟩ := d₀.true_labels hi lbl
  have z {x} (k : x ∈ L) := indexed_part W (base_index W h) d₀.ordinal k
  have c := capacity W h hi dn rn nt te (z lbl.1) (z lbl.2.1) (z lbl.2.2.1)
  have im := W.down d₀.dom hi
  have sub : i ⊆ D := (rn.1.1.sub dn).1 _ hi
  obtain ⟨a,k,_,b⟩ := head_size d₀ om o hi lbl h b₀ sr f im sub
  have m := W.down c.lower.idx.1 k
  have p : Fits M t (b₀.left im sub).carrier :=
    ⟨(b₀.left im sub).carrier_mem,compose_injections W (b₀.left im sub).carrier_mem m
      c.lower.tm b (identity_below W m (fun _ l => nt.2.1.1.1 _ nt.1 _ (rn.1.1.1 _ k _ l)))⟩
  exact groups_cc W c (last_groups (b₀.narrow sm inc) (mem_insert i i)
    im (fun _ u => mem_insert_of_mem _ u)
    (fun _ u v => (mem_insert_iff.mp u).resolve_left v) c p (site_groups hi d₀ om o lbl h b₀ sr f c))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
end
