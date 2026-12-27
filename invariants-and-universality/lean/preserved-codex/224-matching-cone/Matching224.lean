import FairModel224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits)

/-- Sufficiency has no unordered support input. -/
theorem matching_sufficient (ad : AD M)
    (ci : CountableIn M I) (cj : CountableIn M J) (u : UF M T U)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (src : Action M I G) (act : Action M J H) (p₀ : Preserves M J H b)
    (h : Matching M I G a J H b T U) :
    OrbitRK M I G a J H b T U := by
  obtain ⟨_,li⟩ := layout_exists ci
  obtain ⟨_,lj⟩ := layout_exists cj
  exact (orbit_iff ad ci cj li lj).mpr
    (reverse_matching ad (zero_one_of_ad M ad) ci cj li lj u ha hb src act p₀ h)

/-- Necessity on the same coded quotient and fair product, relative to
    the precise independent unordered support theorem of §2.2.2. -/
theorem matching_necessary (ad : AD M) (decomp : Unordered M)
    (ci : CountableIn M I) (cj : CountableIn M J) (u : UF M T U)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (src : Action M I G) (ps : Preserves M I G a)
    (act : Action M J H) (p₀ : Preserves M J H b) (co : CompactOn M J H)
    (rk : OrbitRK M I G a J H b T U) :
    Matching M I G a J H b T U := by
  obtain ⟨_,li⟩ := layout_exists ci
  obtain ⟨_,lj⟩ := layout_exists cj
  have z : ZeroOne M := zero_one_of_ad M ad
  obtain ⟨A₀,K,Δ,a₀,l,r⟩ := forward_common ad z decomp ci cj li lj u ha hb src ps act p₀ co
    ((orbit_iff ad ci cj li lj).mp rk)
  exact ⟨A₀,K,Δ,a₀,fun i h => legal_of_common ad z (l i h),r⟩

theorem matching_iff (ad : AD M) (decomp : Unordered M)
    (ci : CountableIn M I) (cj : CountableIn M J) (u : UF M T U)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (src : Action M I G) (ps : Preserves M I G a)
    (act : Action M J H) (p₀ : Preserves M J H b) (co : CompactOn M J H) :
    OrbitRK M I G a J H b T U ↔ Matching M I G a J H b T U :=
  ⟨matching_necessary ad decomp ci cj u ha hb src ps act p₀ co,
   matching_sufficient ad ci cj u ha hb src act p₀⟩

theorem physical_matching_iff (ad : AD M) (decomp : Unordered M)
    (ci : CountableIn M I) (cj : CountableIn M J) (u : UF M T U)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (src : Action M I G) (ps : Preserves M I G a)
    (act : Action M J H) (p₀ : Preserves M J H b) (co : CompactOn M J H)
    (li : Layout M I e) (lj : Layout M J d) :
    IU224.RK M I G a e J H b d T U ↔ Matching M I G a J H b T U :=
  (orbit_iff ad ci cj li lj).symm.trans
    (matching_iff ad decomp ci cj u ha hb src ps act p₀ co)

theorem matching_of_inputs (ad : AD M) (s : FiniteSlices M)
    (c : ∀ J, CountableIn M J → CaptureFor M J)
    (ci : CountableIn M I) (cj : CountableIn M J) (u : UF M T U)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (src : Action M I G) (ps : Preserves M I G a)
    (act : Action M J H) (p₀ : Preserves M J H b) (co : CompactOn M J H) :
    OrbitRK M I G a J H b T U ↔ Matching M I G a J H b T U :=
  matching_iff ad (unordered_conditional M (fair_facts_of_ad M ad) s c)
    ci cj u ha hb src ps act p₀ co

end Joined224
