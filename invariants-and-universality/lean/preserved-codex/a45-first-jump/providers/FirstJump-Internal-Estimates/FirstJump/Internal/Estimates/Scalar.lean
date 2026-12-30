import FirstJump.Internal.Estimates.Rectangle
import FirstJump.Scalar.Internal

/-! Use the actual scalar transforms of the internal provider. An integer
upper bound on each density suffices. The determinant depth is fixed before
the two prefix lengths are quantified. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
open FirstJump.Scalar.Internal
variable {X Z Y W U B : Real M} {m k ℓ n p q : N M}

def action (X r : Real M) := transform r X
def stripCost (ℓ : N M) : Dyad M := ⟨Scalar.Internal.eight M ⊠ ℓ ⊠ ℓ,0⟩
def determinantCost (n : N M) : Dyad M :=
  ⟨Scalar.Internal.scale (pow n) ⊠ Scalar.Internal.scale (pow n),0⟩

theorem scalar_marginal (h : triple (1 : N M) ≤ ℓ) (u : Strip ℓ X) :
    Marginal (action X) (stripCost ℓ) := by
  intro m Y
  have l : 1 < ℓ :=
    tll (by simpa only [p0] using strictR (1:N M) (show (0:N M) < 1 from next _)) (ll (leP _ _) h)
  have a : vol (fun r => Cyl r m = Cyl Y m) m ≤ Dyad.unit m := by
    unfold vol
    rw [cylinder_size]
    exact Dyad.le_self _
  obtain ⟨U,s,p⟩ := code_bound (cylinder_region Y m) (cylinderL m Y) a
  obtain ⟨B,_,b,g⟩ := Scalar.Internal.marginal h u U
  change Ceiling _ ⟨_,plus m 0⟩
  rw [p0]
  apply price_ae (b _ _ _ p) (cut_positive l)
  intro k
  obtain ⟨E,t,e⟩ := g k
  refine ⟨E,t,fun r f => ?_⟩
  exact Classical.byContradiction fun v => f.2 (((e r v).2 0).mpr ((s _).mpr f.1))

theorem scalar_joint (x : Interior X) (z : Interior Z)
    (h : Scalar.Internal.Separated X Z ∨ Scalar.Internal.Separated Z X)
    (l : 0 < absDet X Z n) :
    Joint (action X) (action Z) (determinantCost n) := by
  intro m k Y W
  obtain ⟨U,s,p⟩ := code_bound (rectR m k Y W) (rectL m k Y W) (rect_mass m k Y W)
  obtain ⟨B,_,_,b,g⟩ := Scalar.Internal.joint x z h U
  change Ceiling _ ⟨_,plus k (plus m 0)⟩
  rw [p0]
  apply price_ae (b _ _ _ _ p l) l
  intro i
  obtain ⟨E,t,e⟩ := g i
  refine ⟨E,t,fun r f => ?_⟩
  apply Classical.byContradiction
  intro v
  apply f.2
  apply ((e r v).2.2 0).mpr
  apply (s _).mpr
  unfold rect
  rw [(unpair _ _).1,(unpair _ _).2]
  exact f.1

theorem scalar_local {r : Real M} (u : NonDyadic (transform r X)) (m : N M) :
    ∃ n, ∀ s Z, Agree r s n → Agree X Z n → Agree (transform r X) (transform s Z) m := by
  obtain ⟨U,t⟩ := solo_open (cylinder_region (transform r X) m)
    (cylinderL m (transform r X)).overt
  obtain ⟨B,h⟩ := marginal_law X U
  have p : OpenAt B 0 r := (h.exact 0 r).mpr fun y g => (t y).mpr (by
    rw [unique_image u (transform_graph r X) g])
  obtain ⟨n,f⟩ := (realized_open h 0 r).mp p
  refine ⟨ev n,fun s Z a e => ?_⟩
  have b := transform_graph s Z n
  unfold Cell at b
  rw [←rank_agree (pair_agreement a).1,←rank_agree (pair_agreement a).2,
    ←rank_agree (e.mono (leP _ _))] at b
  have j := (t _).mp (stage_open _ (f _ b))
  exact agreeCyl (by rw [←j];exact IU821FO.own _ _)

theorem scalar_regular (h : triple (1 : N M) ≤ ℓ) (u : Strip ℓ X) :
    Regular (action X) := by
  refine ⟨fun r => transformD M r (RV.const _),fun m i => ?_⟩
  obtain ⟨_,_,_,g⟩ := Scalar.Internal.marginal h u X
  obtain ⟨E,t,e⟩ := g i
  refine ⟨E,t,fun r j => ?_⟩
  apply Classical.byContradiction
  intro v
  obtain ⟨n,f⟩ := scalar_local (e r v).1 m
  exact j ⟨n,fun s a => f s X a (fun _ _ => rfl)⟩

end FirstJump.Internal.Estimates
