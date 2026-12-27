import F223Majority
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}

/-- The printed "at least half" bad-child test, with ties counted
as errors. The tally runs through the internal generator indices. -/
def Crowded (n : N M) (σ : N M → Real M → Real M) (P : Real M → Prop) (r : Real M) :=
  n ≤ tally (ev n) (fun i => P (σ i r))

def HalfBound (n : N M) (σ : N M → Real M → Real M) (k : N M) :=
  ∀ (l : N M) (P R : Real M → Prop), Region M P → Local l P →
    stretch (size P l) k ≤ pow l → Region M R → Local l R →
    (∀ r, R r → Crowded n σ P r) → stretch (size R l) (S k) ≤ pow l

theorem split_crowded {P : Real M → Prop} (d : Signals M σ) (p : Region M P)
    (v : Ballot n Q) (z : Split (ev n) Q σ P r₀) : Crowded n σ P r₀ := by
  let R := fun i => P (σ i r₀)
  have a : LocalPred M R := fun i => p (d i (RV.const _))
  apply (total _ _).resolve_right
  intro e
  have b : n < tally (ev n) (fun i => ¬R i) := by
    apply (split_lt _ _).resolve_right
    intro h
    have k := tll (strictR (tally (ev n) (fun i => ¬R i)) e) (monoL n h)
    rw [comm _ (tally (ev n) R),tally_sum _ a] at k
    exact ir (ev n) k
  exact z (v.2 (fun i => ¬R i) (fun i => (a i).neg) b)

theorem from_half (d : Signals M σ) (v : Ballot n Q) (h : HalfBound n σ l) :
    CubeGap (ev n) Q σ l :=
  fun i P R p a b r e k => h i P R p a b r e (fun _ t => split_crowded d p v (k _ t))

theorem majority_defeat (ad : AD M) (o : Obstruction x 1 G C₀ E₀) (p : Eventual G 1)
    (a : 0 < n) (d : Signals M σ) (s : Shifts x (ev n) σ)
    (k : S (S 1) ≤ l) (h : HalfBound n σ l) : False := by
  obtain ⟨Q,v⟩ := majority a
  exact defeat ad o p d s v.1 k (gap_of_cube d s (from_half d v h))

end IU223FO.Fixed
