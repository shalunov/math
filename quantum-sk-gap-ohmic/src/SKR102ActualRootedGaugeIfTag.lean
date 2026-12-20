module

public import SKR102OriginalOperatorGaugeClient
public import SKR102PhysicalSpinRateTilt
public import SKSlabHeat18
public import SKR102MarkedFilmStaticReceiver

@[expose] public section


noncomputable section
open Micro Filter Set MeasureTheory SK.Next17 SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical
namespace SK.Slab18

variable {n m : ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- The one remaining physical interface to the tagged calendar
proof, using any exact shared spectral and Dyson frame from Pass18. -/
def R102RootedTagAtActualFrames {Γ β t : ℝ} (hb : 0<β) (g : Sample n)
    (a w : Fin (m+1)→ℝ) (hw : ∀ j,0<w j) (v : Cube n) (θ : ℝ) : Prop :=
  ∀ (b : Frame17 n m) (e : Index n m→ℝ) {M : ℝ} (lo : ∀ i,-M≤e i),
    spectral Γ β g a w 1 b e →
    (∀ x r,0≤r → HasSum (fun k=>dysonWord
      (r102OriginalUnperturbedSlabHeat (rate_pos hw) (drive n β a w 1) Prod.fst (energy g))
      (insert n m Γ) x k r) (spectralOrbit b e lo r x)) →
    let R : Frame17 n m := r102CommonSpinOccupationBasis
    let T := spectralOrbit b e lo
    let K : Kern := ∑ i,a i • probeMark hb (w i)
    (∫ H,Real.exp (θ*(film v H 0-film v H t)) ∂tiltedPathLaw Γ β K g) =
      (∑' i,⟪R i,T (β-t) (r102FilmGaugeOp v (-θ) (T t (r102FilmGaugeOp v θ (R i))))⟫_ℝ) /
      (∑' i,Real.exp (-β*e i))

/-- Exact rooted two-pin estimate for the true original positive-mode
Gibbs history, with the sole literal normalized tagged trace receiver
as an explicit input. Both spectral frames are chosen from the actually
validated common-D Hamiltonian. -/
theorem r102_original_rooted_mgf_from_actual_tag (hn : 0<n) {Γ β t : ℝ}
    (hg : 0≤Γ) (ht : 0<t) (ht' : t<β) (g : Sample n)
    (a w : Fin (m+1)→ℝ) (hw : ∀ j,0<w j)
    (v : Cube n) (θ : ℝ)
    (hTag : R102RootedTagAtActualFrames (Γ:=Γ) (t:=t) (ht.trans ht') g a w hw v θ) :
    (∫ p,Real.exp (θ*(film v p 0-film v p t)) ∂tiltedPathLaw Γ β
      (∑ j,a j • probeMark (ht.trans ht') (w j)) g) ≤ tiltBill n Γ β θ := by
  have hb := ht.trans ht'
  let h := θ/2
  have hh : 2*h=θ := by unfold h; ring
  let Γ' := Γ*Real.cosh θ
  let b₀ := slabFrame β a w 1 n
  let d₀ := slabEnergy β g a w 1
  let A := slabFloor β g a w 1
  let Ω := rates n w
  let f := drive n β a w 1
  let D := r102OriginalUnperturbedSlabD Ω f Prod.fst (energy g)
  have hΩ : ∀ j,0<Ω j := rate_pos hw
  have hA : 0≤A := r102_original_slab_bound_nonneg hΩ f (energy g)
  have lo₀ : ∀ j,-A≤d₀ j := r102_original_unperturbed_slab_energy_floor hΩ f (energy g)
  have orig := driven_spectral β g a w hw 1
  obtain ⟨b,e,lo,hSpec,_,_,_,hGraph,_,_,_,_,hDuh⟩ :=
    original_evolution hn Γ β g a w 1 b₀ d₀ hA lo₀ orig
  obtain ⟨b',e',lo',hSpec',_,_,_,hGraph',_,_,_,_,_⟩ :=
    original_evolution hn Γ' β g a w 1 b₀ d₀ hA lo₀ orig
  have Hord (x : Space n m) (r : ℝ) (hr : 0≤r) :
      HasSum (fun k=>dysonWord (r102OriginalUnperturbedSlabHeat hΩ f Prod.fst (energy g))
        (insert n m Γ) x k r) (spectralOrbit b e lo r x) :=
    ordered_sum b₀ b d₀ e (insert n m Γ) hA lo₀ lo hDuh x hr
  let : Infinite (Index n m) := index_infinite hn m
  let enc : ℕ≃Index n m := nonempty_equiv_of_countable.some
  have hMode (i : Index n m) : ∃ x : D.domain,
      (x:Space n m)=b i ∧ D x-insert n m Γ (x:Space n m)=e i • (x:Space n m) := by
    have H := (hGraph _ _).mp (on_basis b e i)
    let x : D.domain := ⟨b i,by
      change Memℓp (fun j=>d₀ j*b₀.repr (b i) j) 2
      have e0 : (fun j=>d₀ j*b₀.repr (b i) j)=⇑(b₀.repr (e i • b i+insert n m Γ (b i))) :=
        funext fun j=>(H j).symm
      rw [e0]
      exact (b₀.repr (e i • b i+insert n m Γ (b i))).property⟩
    refine ⟨x,rfl,?_⟩
    have eq0 := graph_unique (r102_spectral_number_repr b₀ d₀ x) H
    exact (congrArg (fun y : Space n m => y - insert n m Γ (b i)) eq0).trans
      (add_sub_cancel_right _ _)
  have hDom (x : D.domain) : ∃ z : (r102SpectralNumber b' e').domain,
      (z:Space n m)=x ∧ r102SpectralNumber b' e' z=D x-insert n m Γ' (x:Space n m) := by
    have hw₀ : graph b' e' x (D x-insert n m Γ' (x:Space n m)) := by
      apply (hGraph' _ _).mpr
      rw [sub_add_cancel]
      exact r102_spectral_number_repr b₀ d₀ x
    let z : (r102SpectralNumber b' e').domain := ⟨x,by
      change Memℓp (fun j=>e' j*b'.repr (x:Space n m) j) 2
      rw [show (fun j=>e' j*b'.repr (x:Space n m) j)=
        ⇑(b'.repr (D x-insert n m Γ' (x:Space n m))) from funext fun j=>(hw₀ j).symm]
      exact (b'.repr (D x-insert n m Γ' (x:Space n m))).property⟩
    exact ⟨z,rfl,graph_unique (r102_spectral_number_repr b' e' z) hw₀⟩
  have AZ := hSpec.2.1 β hb
  have BZ := hSpec'.2.1 β hb
  have hUpper := r102_original_rooted_tagged_operator_trace_le Ω f Prod.fst (energy g) v h Γ
    b e lo enc b' e' ht ht' hSpec.2.1 BZ hMode (by rw [hh]; exact hDom)
  have hMark := hTag b e lo hSpec Hord
  have hr := r102_exact_physical_rate_tilt b₀ b b' d₀ e e' hg hb lo hGraph hGraph' AZ BZ
  have hZ : 0 < ∑' i,Real.exp (-β*e i) := partition_pos e β AZ
  rw [hMark,div_le_iff₀ hZ,tiltBill]
  rw [hh] at hUpper
  exact hUpper.trans hr


end SK.Slab18
