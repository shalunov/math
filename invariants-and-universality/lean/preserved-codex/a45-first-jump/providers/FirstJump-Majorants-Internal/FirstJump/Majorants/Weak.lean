import FirstJump.Majorants.Coarse
/-! Weak continuity in the dyadic completion. A positive L² name is an internal
Cauchy sequence of nonnegative dyadic cylinder functions. Signed names are
differences of two positive names. No bound on the tests in L∞ is assumed. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal.L2
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {I J K : Γ → N M} {i j k : N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}

variable {F H T U : Real M → N M} {P : Real M → Prop} {c : Coins m}

variable {V W : Fn M}

/-- Each header at (i,0) contains the partition depth and denominator exponent.
The other entries are numerators on the canonical words of that depth. -/
def width (V : Fn M) (i : N M) := lo (V (cp i 0))
def den (V : Fn M) (i : N M) := hi (V (cp i 0))
def entry (V : Fn M) (i p : N M) (x : Real M) :=
  stretch (V (cp i (S (Cyl x (width V i))))) (IU823FO.cut p (den V i))

theorem entryM (v : Inside V) (i p : N M) : Measured (entry V i p) :=
  fun x => stretchD ((FnV.fixed v).call ((Num.const _).cp (cylD x (Num.const _)).s)) (Num.const _)

theorem entryW (V : Fn M) (i p : N M) : Energy.Window (width V i) (entry V i p) := by
  intro x y e
  rw [entry,entry,cyl_eq e]

theorem entry_bound (v : Inside V) (i : N M) :
    ∃ b, ∀ p x, entry V i p x ≤ stretch (pow p) b := by
  have w : Inside (fun j => V (cp i (S j))) :=
    graph_exists ((FnV.fixed v).call ((Num.const _).cp (Num.norm (IU823FO.V.root M)).s))
  obtain ⟨b,h⟩ := finite_bound w (S (lastWord (width V i)))
  refine ⟨b,fun p x => ?_⟩
  have t := ll (h _ (ltS.mpr (level_le _ _ ⟨x,rfl⟩))) (.inr (Cubical.depth_large b))
  rw [entry,scaled_pow]
  apply ll (stretch_mono _ t)
  obtain ⟨l,e⟩ := apart (Radius.cut_small p (den V i))
  exact ll (Radius.grows _ l) (.inl (by rw [← stretch_assoc,← e]))

/-- Normalized finite squared distance is at most 2^(-k), on all sufficiently
fine common denominators and all common refinements of the two partitions. -/
def Cauchy (V : Fn M) := Inside V ∧ ∀ k, ∃ r, ∀ i j, r ≤ i → r ≤ j →
  ∃ p₀, ∀ p, p₀ ≤ p → ∀ {m : N M} (c : Coins m), width V i ≤ c.width → width V j ≤ c.width →
    stretch (norm c (entry V i p) (entry V j p)) k ≤ unit m p

def PositivePair (g f V : Fn M) (h k r : N M) :=
  ∀ i j n t, r ≤ i → r ≤ j → r ≤ n → r ≤ t →
    ∃ p₀, ∀ p, p₀ ≤ p → ∀ {m : N M} (c : Coins m),
      width V i ≤ c.width → width V j ≤ c.width → n ≤ c.width → t ≤ c.width →
      Approx (dot c (approx g h n p) (entry V i p))
        (dot c (approx f h t p) (entry V j p)) k (unit m p)

theorem positive_pair (v : Brackets g) (u : Coherent g) (s : Rounding.Cube g)
    (y : Cauchy V) (h k : N M) :
    ∃ l r, ∀ {f : Fn M}, Brackets f → Coherent f → Rounding.Cube f →
      Reads (Chart.record g) (Chart.record f) l → PositivePair g f V h k r := by
  let q := S (S k)
  obtain ⟨r,e⟩ := y.2 (ev q)
  obtain ⟨a,b⟩ := entry_bound y.1 r
  let d := width V r
  obtain ⟨l,w⟩ := clopen_pairing v u h d a q
  refine ⟨l,plus r d,fun {f} vf uf sf z i j n t hi hj hn ht => ?_⟩
  have m₁ := ll (leQ r d) hn
  have m₂ := ll (leQ r d) ht
  obtain ⟨pi,ei⟩ := e i r (ll (leP _ _) hi) (refl _)
  obtain ⟨pj,ej⟩ := e r j (refl _) (ll (leP _ _) hj)
  obtain ⟨pn,en⟩ := w vf uf z n t m₁ m₂
  refine ⟨plus pi (plus pj pn),fun p d₀ _ c ci cj cn ct => ?_⟩
  have cd := ll m₁ cn
  have c₀ := ll (leQ pi (plus pj pn)) d₀
  exact Approx.three
    (test_transfer c (entryM y.1 _ _) (entryM y.1 _ _) (approxM v.inside _ _ _)
      (approx_cap s _ _ _) (ei p (ll (leP _ _) d₀) c ci cd))
    (en p (ll (leQ _ _) c₀) c (entryM y.1 _ _) (entryW V r p) cn ct (b p))
    (test_transfer c (entryM y.1 _ _) (entryM y.1 _ _) (approxM vf.inside _ _ _)
      (approx_cap sf _ _ _) (ej p (ll (leP _ _) c₀) c cd cj))

/-- Compare signed pairings by cross addition, avoiding any external real or
integer operations. The two test indices and two martingale levels may all
be chosen independently in a common tail. -/
def SignedPair (g f V W : Fn M) (h k r : N M) :=
  ∀ i j n t, r ≤ i → r ≤ j → r ≤ n → r ≤ t →
    ∃ p₀, ∀ p, p₀ ≤ p → ∀ {m : N M} (c : Coins m),
      width V i ≤ c.width → width V j ≤ c.width →
      width W i ≤ c.width → width W j ≤ c.width → n ≤ c.width → t ≤ c.width →
      Approx (plus (dot c (approx g h n p) (entry V i p)) (dot c (approx f h t p) (entry W j p)))
        (plus (dot c (approx f h t p) (entry V j p)) (dot c (approx g h n p) (entry W i p)))
        k (unit m p)

def WeakAt (g : Fn M) :=
  ∀ h V W, Cauchy V → Cauchy W → ∀ k, ∃ l r, ∀ {f : Fn M},
    Brackets f → Coherent f → Rounding.Cube f → Reads (Chart.record g) (Chart.record f) l →
      SignedPair g f V W h k r

theorem Approx.add (u : Approx x y (S k) a) (v : Approx z t (S k) a) :
    Approx (plus x z) (plus y t) k a := by
  have l := sum_mono u.1 v.1
  have r := sum_mono u.2 v.2
  rw [add_swap _ a,← stretch_add,← stretch_add,stretch_s,stretch_s,add_swap _ _ a a] at l r
  exact ⟨ev_cancel l,ev_cancel r⟩

theorem weak_continuity (v : Brackets g) (u : Coherent g) (s : Rounding.Cube g) : WeakAt g := by
  intro h V W A B k
  obtain ⟨l,r,e⟩ := positive_pair v u s A h (S k)
  obtain ⟨m,t,w⟩ := positive_pair v u s B h (S k)
  refine ⟨plus l m,plus r t,fun {f} a b c z i j n p hi hj hn hp => ?_⟩
  have r₀ := leP r t
  have t₀ := leQ r t
  obtain ⟨x,s₁⟩ := e a b c (smaller z (leP _ _)) i j n p (ll r₀ hi) (ll r₀ hj) (ll r₀ hn) (ll r₀ hp)
  obtain ⟨y,s₂⟩ := w a b c (smaller z (leQ _ _)) i j n p (ll t₀ hi) (ll t₀ hj) (ll t₀ hn) (ll t₀ hp)
  refine ⟨plus x y,fun d h₀ _ C vi vj wi wj n₀ p₀ => ?_⟩
  exact Approx.add (s₁ d (ll (leP _ _) h₀) C vi vj n₀ p₀)
    (Within.sym (s₂ d (ll (leQ _ _) h₀) C wi wj n₀ p₀))

end FirstJump.Majorants.Internal.L2
