import MartinLR.Grid.Ranks
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
variable {P G : N M → Prop} {α : Real M} {r p C : N M}

def quartic (k : N M) := k*k*k*k
def limitExp (p r : N M) := p + 3*r

theorem root_slack (e : RootExponent k r) : pow r * quartic k ≤ pow (3*r) := by
  obtain ⟨m,_,u,rfl⟩ := e
  have a := le_of_lt u
  have b := ll (mul_rle a k) (mul_lle _ a)
  have g := ll (mul_rle b _) (mul_lle _ b)
  unfold quartic
  rw [show k*k*k*k = k*k*(k*k) by grind]
  apply ll (mul_lle _ g)
  rw [←powPlus,←powPlus,←powPlus]
  apply mpow
  exact slack (4*S m+8) (by grind)

theorem quartic_large (h : C ≤ k) (b : 2 ≤ k) : C * (k*S k) ≤ quartic k := by
  have e : S k ≤ k*k := by
    obtain ⟨z,rfl⟩ := apart b
    rw [succ_add,plus_eq]
    exact slack (1+3*z+z*z) (by grind)
  exact ll (mul_rle h _) (ll (mul_lle k (mul_lle k e)) (Or.inl (by unfold quartic;grind)))

def mass (n : N M) (f : Fn M) (P : N M → Prop) :=
  sigma n (fun i => f i * bit (P i))

theorem mass_le (u : Inside f) (v : Inside g) (a : LocalPred M P) (b : LocalPred M G)
    (h : ∀ i, i < n → P i → g i ≤ q → G i) :
    q*mass n f P ≤ q*mass n f G + sigma n (fun i => f i*g i) := by
  have p := fnProd u (pos_in (P:=P) a)
  have m := fnProd u (pos_in (P:=G) b)
  unfold mass
  rw [←sum_lmul _ p,←sum_lmul _ m,←sum_add (fnProd (inside_const _) m) (fnProd u v)]
  apply sigma_mono (fnProd (inside_const _) p)
    (fnPlus (fnProd (inside_const _) m) (fnProd u v))
  intro i hi
  by_cases s : P i
  · rw [bit_eq s,show f i*1 = f i from times_one _]
    rcases total (g i) q with e|e
    · rw [bit_eq (h _ hi s e),show f i*1 = f i from times_one _]
      exact leP _ _
    rw [show q*f i = f i*q from times_comm _ _]
    exact ll (mul_lle _ (le_of_lt e)) (leQ _ _)
  rw [bit_ne s,←mul_eq _ 0,times_zero,←mul_eq _ 0,times_zero]
  exact zle _

/-- The root has length R in a common finite refinement and the unit
    interval has length 2^p R. Scores g are numerator costs B_n+Q_n
    with denominator q. The absolute weight bound is on this scale. -/
theorem root_failure {R : N M}
    (u : Inside f) (v : Inside g) (a : LocalPred M P) (b : LocalPred M G)
    (d : 0 < q) (s : 0 < R) (e : RootExponent k r)
    (weight : sigma n (fun i => f i*g i) ≤ quartic k * (pow p * R) * q)
    (timely : 4*R ≤ pow r * mass n f P)
    (true_on : ∀ i, i < n → P i → g i ≤ q * pow (limitExp p r) → G i) :
    R < pow r * mass n f G := by
  let Z := q * pow (limitExp p r)
  have y := mul_lle (pow r) (mass_le u v a b true_on)
  have w := mul_lle (pow r) weight
  have rr : pow r * (quartic k * (pow p * R) * q) ≤ Z * R := by
    rw [show pow r * (quartic k * (pow p * R) * q) =
      pow r * quartic k * (pow p * R * q) by grind]
    apply ll (mul_rle (root_slack e) _)
    exact Or.inl (by dsimp [Z,limitExp];rw [powPlus];grind)
  have low := mul_lle Z timely
  rw [show Z*(pow r * mass n f P) = pow r*(Z*mass n f P) by grind] at low
  have x := ll low y
  rw [show ∀ a b : N M, pow r*(a+b) = pow r*a+pow r*b from fun _ _ => times_add _ _ _] at x
  have h : Z*(4*R) ≤ Z*(pow r*mass n f G)+Z*R := by
    rw [show Z*(pow r*mass n f G) = pow r*(Z*mass n f G) by grind]
    exact ll x (add_bound (refl _) (ll w rr))
  have t := dropL (mul_pos d (pow_pos (limitExp p r))) (z:=pow r*mass n f G+R)
    (ll h (Or.inl (by dsimp [Z];grind)))
  rw [show 4*R = R+R+R+R by grind] at t
  grind only

/-- Reading a bounded weighted series on the actual reports only once.
    The recorded scale has denominator 2^p R q k(k+1). -/
theorem weight_eventual {R : N M} (l : C+2 ≤ k)
    (w : sigma n f ≤ C * (k*S k) * (pow p*R) * q) :
    sigma n f ≤ quartic k * (pow p*R) * q :=
  ll w (mul_rle (mul_rle (quartic_large (ll (leP _ _) l) (ll (leQ _ _) l)) _) _)

def timelyPrinted (em : Fn M) (k : N M) (W : Fn M) (r R last : N M)
    (p : N M → Prop) (word : Fn M) :=
  p last ∧ ∀ j, j ≤ last → p j → pow r * mass j W p < 4*R →
    ∃ i, em (cp k i) = cp 1 (word j)

theorem completed_timely {em : Fn M} {R last : N M} {word : Fn M}
    (z : ∀ b, ¬Printed em k b α)
    (h : timelyPrinted em k f r R last P word) (c : InCyl α (word last)) :
    4*R ≤ pow r * mass last f P := by
  apply (total _ _).resolve_right
  intro e
  obtain ⟨i,a⟩ := h.2 last (refl _) h.1 e
  exact z (S i) ⟨i,next _,word last,a,c⟩
end Schedule

end MartinLR.Grid
