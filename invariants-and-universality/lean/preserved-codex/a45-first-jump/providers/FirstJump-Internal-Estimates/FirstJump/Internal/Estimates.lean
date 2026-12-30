import FirstJump.Internal.Estimates.Hypograph
import FirstJump.Internal.Estimates.Formulas
import FirstJump.Internal.Estimates.Canonical
import FirstJump.Internal.Estimates.Receiver

/-! Receiver for the first-jump estimates in an arbitrary IU823FO.Model.
The formalization uses no external ℕ, external measure, real completion,
uniform degree action or monotonicity premise. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Rounding
open FirstJump.Coding.Internal
variable {H : N M → Real M → N M → Fn M}
open FirstJump.Scalar.Internal
variable {X Z R x : Real M} {ℓ L n : N M} {q : Selector M} {A₀ : Scheme M}

def stagePrice (A₀ : Scheme M) (H : N M → Real M → N M → Fn M) (R : Real M)
    (L n : N M) (q : Selector M) (x X : Real M) :=
  prices A₀ H (front R L) L X n x q

def coefficient (ℓ L : N M) (q : Selector M) := restrictedCost (stripCost ℓ) (pow L) q

def Below (A₀ : Scheme M) (H : N M → Real M → N M → Fn M) (R : Real M)
    (ℓ L n : N M) (q : Selector M) (x X : Real M) (b : Dyad M) :=
  Under L (coefficient ℓ L q) (stagePrice A₀ H R L n q x X) b

def Above (A₀ : Scheme M) (H : N M → Real M → N M → Fn M) (R : Real M)
    (ℓ L n : N M) (q : Selector M) (x X : Real M) (b : Dyad M) :=
  Over L (coefficient ℓ L q) (stagePrice A₀ H R L n q x X) b

theorem estimates (h : Majorant H) (l : triple (1 : N M) ≤ ℓ)
    (s : Compatible H R L ℓ A₀) (u : Strip ℓ X) (p : 1 ≤ n) (q : Selector M) (x : Real M) :
    InternalSeq (stagePrice A₀ H R L n q x X) ∧
    Steps L (coefficient ℓ L q) (stagePrice A₀ H R L n q x X) :=
  ⟨(s.valid n p x q X u).1,marginal_steps (scalar_marginal l u)
    (((s.grids u).finite h (cylinder_region _ _)).step n p x q)⟩

theorem cauchy_on_strip (h : Majorant H) (l : triple (1 : N M) ≤ ℓ)
    (s : Compatible H R L ℓ A₀) (q : Selector M) (k : N M) :
    ∀ i, threshold L (coefficient ℓ L q) k ≤ i →
    ∀ j, threshold L (coefficient ℓ L q) k ≤ j →
    ∀ n, 1 ≤ n → ∀ x X, Strip ℓ X →
      Close (stagePrice A₀ H R L n q x X j) (stagePrice A₀ H R L n q x X i) (Dyad.unit k) := by
  intro i a j b n p x X u
  obtain ⟨e,f⟩ := estimates h l s u p q x
  exact cauchy e f k a b

theorem continuous_on_strip (h : Majorant H) (A₀ : Scheme M) (R : Real M)
    (ℓ L n : N M) (q : Selector M) (b : Dyad M) :
    RelativeOpen (Strip ℓ) (fun x X => Below A₀ H R ℓ L n q x X b) ∧
    RelativeOpen (Strip ℓ) (fun x X => Above A₀ H R ℓ L n q x X b) :=
  continuous_limit (H:=stagePrice A₀ H R L n q)
    (fun i _ _ _ => ⟨(A₀ n q i).readDepth H i,fun _ _ _ a w =>
      Layout.price_local h _ _ _ _ _ _ a w⟩) _ _ _

theorem ordered_limit (h : Majorant H) (l : triple (1 : N M) ≤ ℓ)
    (s : Compatible H R L ℓ A₀) (u : Strip ℓ X) (p : 1 ≤ n) {a b : Dyad M}
    (f : Above A₀ H R ℓ L n q x X a) (g : Below A₀ H R ℓ L n q x X b) : a < b :=
  cuts_ordered (estimates h l s u p q x).1 (estimates h l s u p q x).2 f g

theorem separate (h : Majorant H) (l : triple (1 : N M) ≤ ℓ)
    (s : Compatible H R L ℓ A₀) (u : Strip ℓ X) (z : Strip ℓ Z)
    (ne : Scalar.Internal.Separated X Z ∨ Scalar.Internal.Separated Z X) (k : N M) :
    ∃ j, 1 ≤ j ∧ ∀ n, j ≤ n → ∀ x q, q.Matches (action Z) →
      Below A₀ H R ℓ L n q x X (Dyad.unit k) := by
  obtain ⟨d,e⟩ := positive_depth (strip_interior u) (strip_interior z) ne
  have b := scalar_joint (strip_interior u) (strip_interior z) ne e
  exact ⟨cutoff (determinantCost d) (pow L) (startCost H L) k,monoS (zle _),
    separate_uniform (scalar_marginal l u) b ((s.grids u).finite h (cylinder_region _ _)) k⟩

theorem separate_codes (h : Majorant H) (l : triple (1 : N M) ≤ ℓ)
    (s : Compatible H R L ℓ A₀) (u : Strip ℓ X) (z : Strip ℓ Z)
    (ne : Scalar.Internal.Separated X Z ∨ Scalar.Internal.Separated Z X) (k : N M) :
    ∃ j, 1 ≤ j ∧ ∀ n, j ≤ n → ∀ x, ∀ a b t : N M,
      (Selector.mk a b t).Matches (action Z) →
      Below A₀ H R ℓ L n ⟨a,b,t⟩ x X (Dyad.unit k) := by
  obtain ⟨j,p,v⟩ := separate h l s u z ne k
  exact ⟨j,p,fun n f x a b t => v n f x ⟨a,b,t⟩⟩

/-- The bridge from subgraphs of the majorant to its finite dyadic
tables. The only approximation allowance is 2^-d before the conditioning
normalization. -/
def Represents (A₀ : Scheme M) (H : N M → Real M → N M → Fn M)
    (R : Real M) (L n : N M) (q : Selector M) (x X : Real M) (W : Subgraph M) :=
  ∀ d, Ceiling (sliceEvent X R L q W (prefixVertex (Coding.Internal.plan H) x d))
    (deflate (stagePrice A₀ H R L n q x X d + Dyad.unit d) (plus L q.k))

theorem receive {B W : Subgraph M} {b : Dyad M} (ad : AD M)
    (h : Majorant H) (l : triple (1 : N M) ≤ ℓ) (s : Compatible H R L ℓ A₀)
    (u : Strip ℓ X) (p : 1 ≤ n) (j : Charted B) (w : Charted W)
    (o : ∀ m y t, Overt (fun z => B z m y t))
    (e : ∀ v, PairNull (violation B W v)) (f : Represents A₀ H R L n q x X W)
    (cut : Below A₀ H R ℓ L n q x X b) :
    Ceiling (sliceEvent X R L q B (vertex (Coding.Internal.plan H) x)) (deflate b (plus L q.k)) :=
  lower ad l u h j w o e f (estimates h l s u p q x).1 (estimates h l s u p q x).2 cut


/-- Form using the ordinary interleaved product source. -/
theorem receive_joined {B W : Subgraph M} {b : Dyad M} (ad : AD M)
    (h : Majorant H) (l : triple (1 : N M) ≤ ℓ) (s : Compatible H R L ℓ A₀)
    (u : Strip ℓ X) (p : 1 ≤ n) (j : Charted B) (w : Charted W)
    (o : ∀ m y t, Overt (fun z => B z m y t))
    (e : ∀ v, NullSet (fun a => violation B W v (evenTape a) (oddTape a)))
    (f : Represents A₀ H R L n q x X W)
    (cut : Below A₀ H R ℓ L n q x X b) :
    Ceiling (sliceEvent X R L q B (vertex (Coding.Internal.plan H) x)) (deflate b (plus L q.k)) :=
  receive ad h l s u p j w o (fun v => joined_null (e v)) f cut

/-- At a single threshold, simultaneously remove all matching selectors.
The event is still stated on the original four-lane source. -/
theorem reject_events {B W : N M → Subgraph M} (ad : AD M)
    (h : Majorant H) (l : triple (1 : N M) ≤ ℓ) (s : Compatible H R L ℓ A₀)
    (u : Strip ℓ X) (z : Strip ℓ Z)
    (ne : Scalar.Internal.Separated X Z ∨ Scalar.Internal.Separated Z X)
    (j : ∀ n, 1 ≤ n → Charted (B n)) (w : ∀ n, 1 ≤ n → Charted (W n))
    (o : ∀ n, 1 ≤ n → ∀ m y t, Overt (fun v => B n v m y t))
    (e : ∀ n, 1 ≤ n → ∀ v, NullSet (fun a => violation (B n) (W n) v (evenTape a) (oddTape a)))
    (f : ∀ n, 1 ≤ n → ∀ q x, Represents A₀ H R L n q x X (W n)) (k : N M) :
    ∃ i, 1 ≤ i ∧ ∀ n, i ≤ n → ∀ x q, q.Matches (action Z) →
      Ceiling (sliceEvent X R L q (B n) (vertex (Coding.Internal.plan H) x))
        (deflate (Dyad.unit k) (plus L q.k)) := by
  obtain ⟨i,p,g⟩ := separate h l s u z ne k
  refine ⟨i,p,fun n v x q b => ?_⟩
  have r := ll p v
  exact receive_joined ad h l s u r (j n r) (w n r) (o n r) (e n r)
    (f n r q x) (g n v x q b)

end FirstJump.Internal.Estimates
