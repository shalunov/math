import Directed.SliceGraph
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Predictor
/-- Every internal event admits a clopen approximation at every model precision. -/
theorem approximated (ad : AD M) (r : Region M E) (k : N M) :
    ∃ t, approx E (panel t) k := by
  let L₀ := fun (_ e : N M) x => E x ↔ e = S 0
  have d : Requests M L₀ := fun _ e x => (r x).iff (e.eq (Num.const _))
  have s (x) : ∃ e : N M, E x ↔ e = S 0 := by
    by_cases h : E x
    · exact ⟨_,fun _ => rfl,fun _ => h⟩
    exact ⟨0,fun w => (h w).elim,fun y => (sn _ y.symm).elim⟩
  obtain ⟨U,m,T,z,w⟩ := finite_table ad d k (S 0) (fun _ _ => s)
  obtain ⟨t,b⟩ := encode (fun x => assignedD m T (Num.const 0) x) (assignedL m T 0)
  exact ⟨t,z.sub fun x p => byContradiction fun h =>
    p ((w x h 0 (next _)).trans (b x).symm)⟩

theorem distance_zero (ad : AD M) (r : Region M E₁)
    (h : ∀ t k, approx E₁ (panel t) k ↔ approx E₂ (panel t) k) :
    AE (fun x => E₁ x ↔ E₂ x) := by
  intro k
  obtain ⟨t,p⟩ := approximated ad r (S k)
  exact p.next ((h t _).mp p).symm

def hit (E : Real M → Prop) (x : Real M) := ∃ i, E (toggle x (IU8114.sample i))

theorem hitD (d : Region M E) : Region M (hit E) := by
  intro Γ A _ x
  apply D.exN
  exact d (toggleD x.up (sampleD (Num.norm (V.last A))))

theorem hit_ae (ad : AD M) (d : Region M E) (z : Real M) :
    AE (fun x => E (toggle x z) → hit E x) := by
  intro k
  obtain ⟨t,p⟩ := approximated ad d (S k)
  let i := Cyl z (lo t)
  apply ((flip_thin z p).either (flip_thin (IU8114.sample i) p)).sub
  intro x r
  apply or_iff_not_imp_left.mpr
  intro a b
  apply r
  exact fun u => ⟨i,b.mpr (panelL t _ _ (toggle_both (fun _ _ => rfl)
    (agreeCyl (sample_mem _))) ((not_not.mp a).mp u))⟩

theorem reaches (ad : AD M) (d : Region M E) (u : Positive E) : AE (hit E) := by
  let L₀ := fun z x => E (toggle x z) → hit E x
  have r : BiRegion M L₀ := fun z x => (d (toggleD x z)).imp (hitD d x)
  apply (Labels.ae_reverse ad r (certain (hit_ae ad d))).mono
  intro x g
  obtain ⟨k,b⟩ := u
  apply byContradiction
  intro v
  apply b
  apply (flip_thin x (g k)).sub
  intro y a q
  apply v
  apply q
  rwa [toggle_comm x,toggle_cancel]

end Observation

end Directed
