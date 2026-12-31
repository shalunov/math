import MartinLR.Weighted.Dyadic
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
abbrev Process (M : Model.{u}) := N M → Real M → N M
variable {U V₀ P τ : Process M} {c₀ : Coins m}
variable {e C : N M}

theorem mass_sum (c : Coins m) (d : Scalar U) (h : N M) :
    Energy.mass c (partialSum U h) = sigma h (fun i => Energy.mass c (U i)) := by
  have a : (fun i => dot c (U i) (constant 1)) = (fun i => Energy.mass c (U i)) := by
    funext i
    rw [dot_comm,const_dot c (d.row i) 1,times_comm,times_one]
  have y := dot_partial c d (constM 1) h
  rw [dot_comm,const_dot c (Scalar.row (sumD d) _) 1,times_comm,times_one,a] at y
  exact y

def charged (U P : Process M) (i : N M) (r : Real M) :=
  times (U i r) (P i r)
def halted (c : Coins m) (U τ : Process M) (i : N M) :=
  stopped c (τ i) (U i)
theorem chargeD (f : Scalar U) (p : Scalar P) : Scalar (charged U P) :=
  fun i r => timesD (f i r) (p i r)

theorem haltedD (c : Coins m) (f : Scalar U) (t : Scalar τ) :
    Scalar (halted c U τ) := by
  intro Γ A i r v g
  exact massD c (f:=fun z x => U (i z) (patch (τ (i z) (r z)) (r z) x))
    (f v.up (patchD (t v g).up g.up (pointD c (Num.norm (V.last _)))))

theorem mass_terms (c : Coins m) (f : Scalar U) :
    Inside (fun i => Energy.mass c (U i)) := by
  let i := Num.norm (V.root M)
  exact graph_exists (massD c (f:=fun z => U (asN M z))
    (f i.up (pointD c (Num.norm (V.last _)))))

/-- The weighted stopping identity at every internal partial horizon.
The extra factor m comes from using sums for the conditional means. -/
theorem stopping_system (c : Coins m) (f : Scalar U) (p : Scalar P) (t : Scalar τ)
    (v : ∀ i, i < h → Window c.width (U i)) (w : ∀ i, i < h → Window i (P i))
    (s : ∀ i, i < h → Stop c i (τ i)) :
    Energy.mass c (partialSum (charged (halted c U τ) P) h) =
      times m (Energy.mass c (partialSum (charged U P) h)) := by
  have a : Scalar (charged (halted c U τ) P) := chargeD (haltedD c f t) p
  have b : Scalar (charged U P) := chargeD f p
  rw [mass_sum c a,mass_sum c b,←sigma_times _ (mass_terms c b)]
  exact sigma_eq (mass_terms c a) (mult_in (mass_terms c b) _) fun i l =>
    stopping (s i l) (f.row i) (v i l) (p.row i) (w i l)

/-- Program e can be fixed before considering the tape, giving a single
constant at every tape with the same bound C. -/
theorem uniform_paid {L : Table M} {Z : Real M} {G : Fn M} (g : Inside G)
    (f : Semimeasure X L) (u : Codes X L e)
    (b : Summable (universal X) Z G C) :
    Summable L Z G (stretch C (S e)) :=
  cheaper f (uni_semi X) g (uniform_domination f u) b

theorem system_budget (c : Coins m) (f : Scalar U) (p : Scalar P)
    (a : ∀ i, i < h → dot c (U i) (P i) ≤ times C (Energy.mass c (P i)))
    (b : ∀ r, partialSum P h r ≤ e) :
    Energy.mass c (partialSum (charged U P) h) ≤ times C (times m e) := by
  have z := mass_mono c (Scalar.row (sumD p) h) (constM e) b
  change Energy.mass c (partialSum P h) ≤ times m e at z
  rw [mass_sum c p] at z
  apply ll _ (left_mono C z)
  rw [mass_sum c (chargeD f p),←sigma_times _ (mass_terms c p)]
  exact sigma_mono (mass_terms c (chargeD f p)) (mult_in (mass_terms c p) _) a

/-- Dyadic width costs for different lengths use the same denominator
2^(2h) after padding. -/
def padded (Q : Process M) (h i : N M) :=
  scale (pow (ev (IU823FO.cut h i))) (Q i)
theorem paddedD (f : Scalar U) (h : N M) : Scalar (padded U h) := by
  intro Γ A i x u v
  let k := (Num.const h).cut u
  exact timesD (powD (k.add k)) (f u v)

theorem width_system (c : Coins m) (f : Scalar U) (p : Scalar P)
    (a : ∀ i, i < h → dot c (U i) (P i) ≤ stretch (times C (Energy.mass c (P i))) (ev i))
    (b : ∀ r, partialSum P h r ≤ e) :
    Energy.mass c (partialSum (charged (padded U h) P) h) ≤
      times (stretch C (ev h)) (times m e) := by
  apply system_budget c (paddedD f _) p _ b
  intro i l
  rw [padded,dot_scale c _ (f.row _) (p.row _),power_left,times_shift]
  apply ll (stretch_mono _ (a i l))
  obtain ⟨y,z⟩ := apart (le_of_lt l)
  rw [z,cut_plus,←stretch_assoc,ev,ev,ev,add_swap]
  exact refl _

end MartinLR.Weighted
