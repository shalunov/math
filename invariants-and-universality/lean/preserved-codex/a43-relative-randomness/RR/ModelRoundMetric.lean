import RR.ModelRoundRule
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart OpenMass Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {f : Fn M} {j l v k w n : N M} {I U : Real M}

def numerator (w i : N M) := if i < lo w then look w i else 0

/-- The point indexed by w uses denominator 2^(lo w), with zero tail.
The first inequality says that this point lies below the target.
The second bounds 2^(-i) times the converse error by 2^(-j). -/
def Close (f : Fn M) (w j : N M) :=
  (∀ i, numerator w i ≤ pow (lo w)) ∧ ∀ i n,
    stretch (numerator w i) n ≤ stretch (hi (f (cp i n))) (lo w) ∧
    stretch (stretch (lo (f (cp i n))) (lo w)) j ≤
      plus (stretch (stretch (numerator w i) n) j) (pow (plus (plus n (lo w)) i))

theorem fit_close (h : Brackets f) (b : Cube f) (a : Fits (record f) w)
    (e : S j ≤ lo w) : Close f w j := by
  constructor
  · intro i
    unfold numerator
    split
    · exact (fit_intervals h b (a i (by assumption))).1
    exact zle _
  intro i n
  unfold numerator
  split
  · rename_i t
    obtain ⟨u,y⟩ := (fit_intervals h b (a i t)).2 n
    rw [stretch_add] at y
    have r := stretch_mono j y
    rw [stretch_add] at r
    refine ⟨u,ll r (monoR _ ?_)⟩
    have s : stretch (S (1:N M)) n = pow (S n) := by
      rw [pow,stretch_s,← stretch_add,show (1:N M) = S 0 from rfl,ps,p0]
    rw [s,pow,← stretch_assoc,sp,← ps]
    exact pow_mono (ll (monoR _ e) (leP _ _))
  rename_i t
  rw [zero_stretch,zero_stretch,zp]
  refine ⟨zle _,ll (stretch_mono j (stretch_mono (lo w) (b i n))) ?_⟩
  rw [pow,← stretch_assoc,← stretch_assoc,← add_assoc]
  exact pow_mono (monoR _ (ll (ll (.inr (next _)) e) ((total _ _).resolve_right t)))

theorem positive_cut (a : CutAt I v 0 0 0) : ∃ j, CutAt I v 0 1 j := by
  obtain ⟨d,u,h⟩ := a
  rw [Enough,ite_eq_left rfl,zero_stretch,stretch_zero] at h
  let k := plus v (scale d)
  refine ⟨S k,d,u,?_⟩
  rw [Enough,ite_eq_left rfl]
  apply tll _ (stretch_mono _ (Sle.mpr h))
  have z := strictR (pow k) (pow_pos k)
  rw [p0] at z
  rw [stretch_s]
  exact z

theorem lower_persists (a : CutAt I v 0 1 j) (e : j ≤ k) : CutAt I v 0 1 k := by
  obtain ⟨d,u,h⟩ := a
  obtain ⟨m,rfl⟩ := apart e
  refine ⟨d,u,?_⟩
  rw [Enough,ite_eq_left rfl] at h ⊢
  rw [stretch_assoc (low d)]
  exact tll h (grows _ _)

/-- One and the same witness j0 gives the strict mass saving for
every accepted rounding, even if different tapes pick different j. -/
theorem common_ball (h : Brackets f) (b : Cube f) (z : Vanishes U l) (v : N M)
    (base : Real M) :
    let A := law base U
    let I := Listing.run (boxes l v) A
    (∃ j, CutAt I v 0 1 j) ∧ ∃ j₀ a k,
      a < pow k ∧ Ceiling U l j₀ (plus v k) a ∧
        ∀ w j, lo w = S (S j) → CutAt I v 0 1 j → Fits (record f) w → Close f w j₀ := by
  obtain ⟨_,d,_,_,j₀,t,a,k,y,c⟩ := law_radius z v base
  refine ⟨positive_cut d,j₀,a,k,y,c,fun w j e r m => fit_close h b m ?_⟩
  rw [e]
  have p := (total j j₀).resolve_left (fun u => t (lower_persists r u))
  exact monoS (ll (.inr p) (.inr (next _)))

end RR.Internal.Rounding
