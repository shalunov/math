import MartinLR.Weighted.Descriptions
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
variable {R E U V₀ : Fn M} {g d₀ k₀ j₀ : N M}

/-- Numerator of the conditional rank expectation. R is the actual
distribution on orderings restricted to the positive set, and the same
word w is read on the whole good portion of the cell. -/
def fee (R : Fn M) (w g : N M) := times (look g w) (R g)
def expected (R : Fn M) (k w : N M) := sigma k (fee R w)
theorem feeIn (r : Inside R) (w : N M) : Inside (fee R w) :=
  graph_exists (timesD ((Num.norm (V.root M)).look (Num.const _))
    ((FnV.fixed r).call (Num.norm (V.root M))))
theorem mass_lower (r : Inside R) (l : Level n w)
    (o : ∀ g, g < k₀ → R g ≠ 0 → Ordering n g) :
    sigma k₀ R ≤ expected R k₀ w := by
  apply sigma_mono r (feeIn r w)
  intro g a
  unfold fee
  by_cases b : R g = 0
  · rw [b]
    exact zle _
  have s := Grid.scaled_mono ((o _ a b).1 _ l).1 (R g)
  rwa [times_comm 1,times_one] at s

/-- Conditional Markov bound with one-sided approximation errors, in
unnormalized common-denominator arithmetic. -/
theorem tail_bound (r : Inside R) (u : Inside U) (e : Inside E) (l : Level n w)
    (o : ∀ g, g < k₀ → R g ≤ plus (U g) (E g)) (j : N M) :
    times j (sigma k₀ R) ≤ plus (times j (plus (score U n j k₀ w) (sigma k₀ E)))
      (expected R k₀ w) := by
  have a : Inside (fun g => entry U n j g w) := Family.col (entryD u n j) _
  unfold expected score
  rw [←sigma_add a e,←sigma_times _ (inside_add a e),←sigma_add (mult_in (inside_add a e) _) (feeIn r _),
    ←sigma_times _ r]
  apply sigma_mono (mult_in r _) (inside_add (mult_in (inside_add a e) _) (feeIn r _))
  intro g b
  rcases total (look g w) j with h|h
  · apply ll _ (leP _ _)
    rw [entry,ite_eq_left (show top n j g w from ⟨l,h⟩),times_one]
    exact left_mono _ (o _ b)
  exact ll (Grid.scaled_mono (le_of_lt h) _) (leQ _ _)

def six (x : N M) := plus (ev (ev x)) (ev x)
def ten (x : N M) := plus (eight x) (ev x)
def twenty (x : N M) := ev (ten x)

theorem eight_eq (x : N M) : eight x = stretch x (S (S 1)) := by
  rw [show (1:N M) = S 0 from rfl,stretch_s,stretch_s,stretch_s,stretch_zero]
  rfl

theorem six_le (x : N M) : x ≤ six x :=
  ll (leP x x) (leQ _ _)

/-- Density above 3/4, total approximation error at most 1/8 and
10 E ≤ j suffice for a strict majority, with slack at the paper's
.99 and .01. -/
theorem majority (a : six x < eight y) (b : eight z ≤ x)
    (v : ten w ≤ times (pow n) x)
    (q : times (pow n) y ≤ plus (times (pow n) (plus m z)) w) :
    x < ev m := by
  apply (total (ev m) x).resolve_left
  intro h
  have hm : eight m ≤ ev (ev x) :=
    sum_mono (sum_mono h h) (sum_mono h h)
  have f : eight w ≤ times (pow n) x := ll (leP _ _) v
  have r : eight (times (pow n) y) ≤
      plus (times (pow n) (plus (eight m) (eight z))) (eight w) := by
    simp only [eight_eq,power_left,stretch_add]
    rw [stretch_swap m,stretch_swap z,←stretch_add,←stretch_add]
    exact stretch_mono _ (by simpa only [power_left,stretch_add] using q)
  have t := ll r (sum_mono (left_mono _ (sum_mono hm b)) f)
  rw [←times_add,add_assoc,show plus x x = ev x from rfl] at t
  rw [eight_eq,power_left,stretch_swap,←eight_eq,power_left] at t
  exact nlt (cancel_stretch t) a


/-- R is the true subdistribution, V the majorant, U its clopen
approximation and E the coordinate errors. Equal scalings encode (4).
The integer precision can be arbitrarily fine in the model. -/
structure Cell (R V U E : Fn M) (n k d : N M) : Prop where
  realIn : Inside R
  majorIn : Inside V
  approxIn : Inside U
  errorIn : Inside E
  majorOrders : ∀ g, g < k → V g ≠ 0 → Ordering n g
  approxOrders : ∀ g, g < k → U g ≠ 0 → Ordering n g
  majorizes : ∀ g, g < k → R g ≤ V g
  lower : ∀ g, g < k → V g ≤ plus (U g) (E g)
  upper : ∀ g, g < k → U g ≤ plus (V g) (E g)
  cap : sigma k V ≤ pow d
  accurate : eight (sigma k E) ≤ pow d

variable {k d₁ : N M}

theorem Cell.valid (c : Cell R V₀ U E n k d₁) :
    ∀ g, g < k → R g ≠ 0 → Ordering n g := by
  intro g h b
  apply c.majorOrders _ h
  intro e
  apply b
  exact anti (ll (c.majorizes _ h) (.inl e)) (zle _)

theorem Cell.small (c : Cell R V₀ U E n k d₁) (j : N M) : smallList U n j k d₁ := by
  apply no_truncation c.approxIn c.approxOrders
  have h := sigma_mono c.approxIn (inside_add c.majorIn c.errorIn) c.upper
  rw [sigma_add c.majorIn c.errorIn] at h
  have z : ev (sigma k E) ≤ pow d₁ :=
    ll (leP _ _) (ll (leP _ _) c.accurate)
  apply ll (sum_mono h h)
  rw [add_swap,three,timesS,timesS,times_comm 1,times_one]
  exact sum_mono (sum_mono c.cap c.cap) z

theorem Cell.reads (c : Cell R V₀ U E n k d₁) (l : Level n w)
    (a : six (pow d₁) < eight (sigma k R))
    (u : ten (expected R k w) ≤ times (pow t) (pow d₁)) :
    candidate U n (pow t) k d₁ w :=
  ⟨l,.inr ⟨c.small _,l,majority a c.accurate u
    (tail_bound c.realIn c.approxIn c.errorIn l
      (fun _ h => ll (c.majorizes _ h) (c.lower _ h)) _)⟩⟩

end MartinLR.Weighted
