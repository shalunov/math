import IU1772AdmissibleEntries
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
variable (om : O ∈ M) (o : Digits O) (am : A ∈ M)
variable (cm : χ ∈ M) (lm : κ ∈ M) (sm : s ∈ M)
local notation "X₁" => bundle (Ψ j K C A₁)
local notation "φ₀" => StationCode.code (Data.space d₀) om o
local notation "Φ₀" => Statement (Data.space d₀) φ₀ (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) O A n t X₁ j χ (prod χ χ) κ s (prod e t) R₀

include lbl B am cm lm sm in
theorem at_coordinate (h : Hyp M D L) (z : CollectionZF M)
    (ol : O ⊆ L) (lang : ∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A)
    (p : Capacity M n t e) (u : Fits M e D₁)
    (a : H₁ χ) (ns : NumbersFor M (P₀).carrier χ κ s)
    (je : j ∈ e) (k : K ∈ books M D₁ t) (mc : C ∈ M) (subc : C ⊆ D₁)
    (Z : Code P₀) (rd : ReadsTable P₀ R₀ Z) (fm : F ∈ M) (d : Φ₀ F) {G : Set (P₀).Conditions} (g : Generic P₀ G) :
    let Np := extension P₀ G
    let U := sectionH Np χ
    let v := (indexed d₀.space B fm (P := P₀) d).get G
    Stable Np χ ∧ TrimRead P₀ G n t e (Z.get G) ∧ v ∈ U ∧
      Chain M Np n t U (Z.get G) j v ((filterSet P₀ G :: Ψ j K C A₁) ++ [Z.get G]) := by
  intro Np U v
  have W := d₀.space
  have W' := generic_space B g
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
  have a₁ : bundle A₁ ∈ M := bundle_mem W
    (ground_inputs d₀ hi lbl hn ht hy (empty_book (U := D₁) W ht)) (empty_mem W ht)
  have em := p.upper.tm
  have jm := W.down em je
  have xm : X₁ ∈ M := config_mem W ht a₁ (A₀).order_mem (host_mem W ht (A₀).carrier_mem)
    jm (books_iff.mp k).2.1 mc
  have trim := trimTable_read W ht em g rd
  obtain ⟨rt,_,hits,tr⟩ := stationary d₀ hi lbl g B h trim
  obtain ⟨st,idx,tb,gf,f⟩ := station_domain d₀ hi lbl B hn ht hy h z om o ol cm a Z rd g
  have b := growing_params d₀ hi lbl hn ht hy p u sub st a.1 je k mc subc f
  have b' : Hulls.Contains U ((filterSet P₀ G :: Ψ j K C A₁) ++ [Z.get G]) := by
    intro x l
    rcases List.mem_cons.mp l with rfl|m
    · exact gf
    · exact b x m
  have ex := chain_exists W' (sub om) o (lang _ W' sub) (arithmetic d₀ hi lbl g B h rt)
    st (a.2.1.1.1.1 _ a.1 _ lbl.2.1) idx tb tr hits je (Z.mem G) (sub jm) b'
  have r := table_read g Z rd (H := prod e t) rel_sub
  obtain ⟨os,Y₀,pw,ix⟩ := ns
  obtain ⟨nu,good⟩ := statement_value W B o om am hn ht xm jm cm (W.prod cm cm) lm sm
    (W.prod em ht) (trimTable_mem W (P₀).carrier_mem hn ht em) fm d g idx.1 (Z.mem G)
    r.1 r.2 pw rfl a.2.1.1.1 os ix ex
  have row : ∀ y ∈ t, pair j y ∈ Z.get G → Cof M y n ∧ Cof Np y n :=
    fun _ yt w => ⟨((trim.2 j je _ yt).mp w).1,tr j je _ yt w⟩
  refine ⟨st,trim,nu,quality_chain W' o (sub om) (lang _ W' sub) idx.1 rt.1.1 row ?_ good⟩
  intro Y₀
  constructor
  · intro m
    exact ⟨fun _ l => m _ (List.mem_append.mpr (.inl (bundled.mp l))),
      m _ (List.mem_append.mpr (.inr (.head _)))⟩
  rintro ⟨l,y⟩ x t₀
  rcases List.mem_append.mp t₀ with b|b
  · exact l (bundled.mpr b)
  exact (List.mem_singleton.mp b).symm ▸ y
end MixedBV.Ground.Relative.Native.Signed.Fusion.Admissible
end
