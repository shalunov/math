import F223Incidence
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
variable {P R : Real M → Prop}

def colors (d : N M) := ev (pow (S (S d)))

/-- A cut bound involving only counts on one internal finite cube.
At d = 3, the bound is 16 times the parent count plus 8 times the
child count, over 64 permutations. -/
def CutBound (d : N M) :=
  ∀ (n : N M) (P R : Real M → Prop), Region M P → Local n P →
    stretch (size P n) (S (S 1)) ≤ pow n → Region M R → Local n R →
    (∀ a, a < colors d → Local n (fun r => P (motion a r))) →
    count (Incident n (colors d) R P) ≤ plus (stretch (size R n) (S d)) (stretch (size P n) d)

theorem cut_cancel {r p d : N M}
    (h : stretch r (S (S d)) ≤ plus (stretch r (S d)) (stretch p d)) : plus r r ≤ p := by
  rw [stretch_s] at h
  have z := drop_add h
  rw [stretch_s,← stretch_add] at z
  exact cancel_stretch z

theorem half_of_cut {d : N M} (ad : AD M) (h : CutBound d) :
    HalfBound (pow (S (S d))) motion (S (S (1 : N M))) := by
  intro n P R p a b r t v
  obtain ⟨k,f⟩ := local_motion n (colors d) a
  have u : Local (plus n k) P := fun x y e => a x y (e.mono (leP _ _))
  have w : Local (plus n k) R := fun x y e => t x y (e.mono (leP _ _))
  have j := h (plus n k) P R p u (by rw [size_scale p a]; exact scale_le b k) r w f
  have e := cut_cancel (ll (incident_lower ad r p w v) j)
  rw [size_scale r t,size_scale p a,← stretch_add] at e
  rw [stretch_s,← stretch_add]
  exact ll (stretch_mono _ (cancel_stretch e)) b

theorem cut_forbidden {d : N M} (ad : AD M) (o : Obstruction x 1 G C₀ E₀) (h : Eventual G 1)
    (v : CutBound d) : False :=
  majority_defeat ad o h (pow_pos _) (signals M) (shifts x _) (refl _) (half_of_cut ad v)

/-- Consequently a predicted obstruction would violate the same
integer cut inequality simultaneously at *every* internal arity here. -/
theorem cut_violation (ad : AD M) (o : Obstruction x 1 G C₀ E₀) (h : Eventual G 1)
    (d : N M) :
    ∃ (n : N M) (P R : Real M → Prop), Region M P ∧ Local n P ∧
      stretch (size P n) (S (S 1)) ≤ pow n ∧ Region M R ∧ Local n R ∧
      (∀ a, a < colors d → Local n (fun r => P (motion a r))) ∧
      plus (stretch (size R n) (S d)) (stretch (size P n) d) <
        count (Incident n (colors d) R P) := by
  apply byContradiction
  intro bad
  apply cut_forbidden (d:=d) ad o h
  intro n P R p u v r t f
  exact (total _ _).resolve_right (fun l => bad ⟨n,P,R,p,u,v,r,t,f,l⟩)

end IU223FO.Fixed
