import MartinLR.Passage.Law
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
variable {C e l : N M} {L : Real M → Table M}

variable {G F : Process M} {c₀ : Coins m} {d₀ : N M} {J : Catalog X} {Z : Real M}
variable {P : Return M} {r : Real M} {E : Fn M}

def aligned (J : Catalog X) (Z : Real M) (n d l : N M) (x : Real M) :=
  look (alignAt J Z n d l x)

/-- At a finite horizon only numerical accuracy of dyadic frequencies
is required. A common envelope handles clopen and sampling errors. -/
structure Approx (B : Real M) (J : Catalog X) (Z : Real M) (G F : Process M)
    (c : Coins m) (t n d l : N M) (r : Real M) (E : Fn M) : Prop where
  inside : Inside E
  precision : J.precision (keyAt n l r) ≤ plus d c.width
  valid : ∀ g, g < J.count n → aligned J Z n (plus d c.width) l r g ≠ 0 → Ordering n g
  lower : ∀ g, g < J.count n → projected c F l r g ≤
    plus (aligned J Z n (plus d c.width) l r g) (E g)
  upper : ∀ g, g < J.count n → aligned J Z n (plus d c.width) l r g ≤
    plus (projected c F l r g) (E g)
  sample : l ≤ t → ∀ g, g < J.count n →
    scaledHist c (Reading.leftIn B c.width) (G n) l r d g ≤ plus (projected c F l r g) (E g)
  tolerance : ev (eight (sigma (J.count n) E)) ≤ pow (plus d c.width)

theorem Approx.cell (a : Approx B J Z G F c₀ t n d₀ l r E)
    (b : Terminal c₀ F n (J.count n) d₀) :
    Cell (projected c₀ F l r) (projected c₀ F l r) (aligned J Z n (plus d₀ c₀.width) l r)
      E n (J.count n) (plus d₀ c₀.width) :=
  ⟨b.inside l r,b.inside l r,look_in _,a.inside,b.localOrder l r,a.valid,
    fun _ _ => refl _,a.lower,a.upper,b.localCap l r,ll (leP _ _) a.tolerance⟩

theorem Approx.error (a : Approx B J Z G F c₀ t n d₀ l r E)
    (b : Sampled B X P G c₀ C t)
    (v : ∀ y, Reading.leftIn B c₀.width y → Ordering n (G n y)) (p : l ≤ t) :
    Discrepancy (scaledHist c₀ (Reading.leftIn B c₀.width) (G n) l r d₀)
      (aligned J Z n (plus d₀ c₀.width) l r) (fun g => ev (E g)) n (J.count n) (plus d₀ c₀.width) := by
  refine ⟨scale_inside _ (histIn c₀ (Reading.leftR _ _) (Scalar.row b.code n) l r),
    inside_add a.inside a.inside,fun g _ => histogram_order c₀ G v l r d₀ g,?_,?_⟩
  · intro g u
    apply ll (a.sample p g u)
    rw [ev,←add_assoc]
    exact sum_mono (a.lower _ u) (refl _)
  change eight (sigma (J.count n) (fun g => plus (E g) (E g))) ≤ _
  rw [sigma_add a.inside a.inside,eight_eq,stretch_add,←eight_eq]
  exact a.tolerance

/-- One law on the terminal cube for each n, controlling all cells
and cutoffs at that n. There are no stopping or maximal estimates here. -/
structure ApproxOrders (B : Real M) (J : Catalog X) (Z : Real M)
    (G : Process M) (c : Coins m) (t n : N M) : Prop where
  valid : ∀ y, Reading.leftIn B c.width y → G n y < J.count n ∧ Ordering n (G n y)
  data : ∃ F d, Terminal c F n (J.count n) d ∧
    ∀ l r, n ≤ l → l ≤ c.width → ∃ E, Approx B J Z G F c t n d l r E

theorem ApproxOrders.empirical (a : ApproxOrders B J Z G c₀ t n)
    (b : Sampled B X P G c₀ C t) (s : n < t) :
    Empirical B (clopen J Z) G c₀ t n := by
  obtain ⟨F,d,u,v⟩ := a.data
  refine ⟨F,alignAt J Z n (plus d c₀.width),J.count n,d,?_,fun y h => (a.valid y h).1,?_,?_⟩
  · refine ⟨ll (le_of_lt s) b.large,u.code,u.known,u.valid,u.total,
      align_scalar _ _ _ _,align_window _ _ _ _,?_⟩
    intro i x h k
    obtain ⟨E,f⟩ := v i x h k
    exact ⟨_,E,f.cell u⟩
  · intro i w l x _ h g
    obtain ⟨E,f⟩ := v l x h (ll g b.large)
    exact align_exact f.precision Z i w
  intro l x h g
  obtain ⟨E,f⟩ := v l x h (ll g b.large)
  exact ⟨_,f.error b (fun y r => (a.valid y r).2) g⟩

end MartinLR.Weighted
