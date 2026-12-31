import MartinLR.Passage.Bills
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

variable {F : Process M} {T : Rows M} {R : Real M → N M}
theorem rowCodes.atTime (a : rowCodes T) (t : N M) : Scalar (T t) :=
  fun i x => a (Num.const _) i x

def overdraw (T : Rows M) (L : Real M → Table M) (K t : N M) (r : Real M) :=
  stretch K (precision t t) < bill (T t) L t t r

theorem overdrawD (f : rowCodes T) (a : Observer X L e) (K : N M) :
    ChoiceDef M (overdraw T L K) := by
  rw [←a.unique]
  exact fun t r => (stretchD (Num.const _) ((t.add t).add t)).lt
    (billD X f (Num.const _) t t t r)

theorem increasing_loss (f : rowCodes T) (a : Observer X L e)
    (u : ∀ s t, s ≤ t → ∀ i x, T s i x ≤ T t i x)
    (r : Real M) (g : l ≤ t) (y : h ≤ t) (z : s ≤ t)
    (b : bill (T t) L t t r ≤ stretch C (precision t t)) :
    bill (T l) L h s r ≤ stretch C (precision h s) :=
  ll (cheaper_bill (f.atTime l) (f.atTime t) a r (fun i _ => u l t g i r) _)
    (bill_stage (f.atTime t) a r z (bill_horizon (f.atTime t) a r y b))

theorem losses_nested (f : rowCodes T) (a : Observer X L e)
    (u : ∀ s t, s ≤ t → ∀ i x, T s i x ≤ T t i x) (C : N M) :
    nested (overdraw T L C) := by
  intro i j v x h
  exact (total _ _).resolve_left (fun y => nlt (increasing_loss f a u x v v v y) h)

theorem markov_coins (c : Coins m) (u : Measured R) (w : Window c.width R)
    (a : Energy.mass c R ≤ times m (stretch C h)) (l : N M) :
    Thin (fun x => stretch (pow (plus C l)) h < R x) l := by
  let H := stretch (pow (plus C l)) h
  let E := fun x => H < R x
  have p : Region M E := fun r => (Num.const _).lt (u r)
  have v : Local c.width E := by
    intro x y g a
    unfold E
    rwa [←w x y g]
  apply Reading.clopen_thin p v
  have b := mass_mono c (F:=fun x => times H (ind E x))
    (fun r => timesD (Num.const _) (indM p r)) u (by
      intro x
      unfold ind
      split
      · rw [times_one]
        exact le_of_lt (by assumption)
      rw [times_zero]
      exact zle _)
  have d : m = pow c.width := Card.eq (P:=Level c.width)
    ⟨_,(look_in c.list).repr.choose_spec ▸ c.full⟩ (level_count _)
  have k := ll b a
  rw [times_mass _ _ (indM p),ind_mass _ p v,show H = stretch (pow (plus C l)) h from rfl,
    times_shift,power_left,stretch_assoc,stretch_swap (size E c.width) C l,
    times_comm m,times_shift] at k
  have q := cancel_stretch k
  have o := ll q (Grid.scaled_mono (le_of_lt (Cubical.depth_large C)) m)
  rw [power_left] at o
  exact ll (cancel_stretch o) (.inl d)

/-- The diagonal budget controls all three horizons separately.
One can use different finite terminal resolutions in different estimates. -/
theorem costs_conull (f : rowCodes T) (a : Observer X L e)
    (u : ∀ s t, s ≤ t → ∀ i x, T s i x ≤ T t i x)
    (w : ∀ t i, i < t → Window t (T t i))
    (p : ∀ t, ∃ m, ∃ c : Coins m, t ≤ c.width ∧
        Energy.mass c (bill (T t) L t t) ≤ times m (stretch C (precision t t))) (l : N M) :
    Thin (fun x => ¬bounded T L x) l := by
  let K := pow (plus C l)
  have z (i : N M) : Window i (bill (T i) L i i) :=
    billW (f.atTime i) a _ _ (refl _) (w i)
  have y (i : N M) : Local i (overdraw T L K i) := by
    intro x y g b
    unfold overdraw
    rwa [←z i x y g]
  have b (i : N M) : Thin (overdraw T L K i) l := by
    obtain ⟨m,c,h,v⟩ := p i
    exact markov_coins c (billM (f.atTime i) a _ _)
      (fun _ _ r => z _ _ _ (r.mono h)) v l
  apply (union_price (overdrawD f a K) (losses_nested f a u K) (fun i => (y i).overt) b).sub
  intro r q
  apply Classical.byContradiction
  intro no
  apply q
  refine ⟨K,fun t h s => ?_⟩
  let i := plus t (plus h s)
  exact increasing_loss f a u r (leP t (plus h s)) (ll (leP h s) (leQ t _))
    (ll (leQ h s) (leQ t _)) ((total _ _).resolve_right (fun v => no ⟨i,v⟩))

def simultaneousPaid (X : Real M) (F : Process M) (x : Real M) :=
  ∀ e L, Observer X L e → paid F L x

theorem all_observers (ad : AD M) (X : Real M) (f : rowCodes T)
    (u : ∀ s t, s ≤ t → ∀ i x, T s i x ≤ T t i x)
    (w : ∀ t i, i < t → Window t (T t i))
    (p : ∀ e L, Observer X L e → ∃ C, ∀ t, ∃ m, ∃ c : Coins m, t ≤ c.width ∧
        Energy.mass c (bill (T t) L t t) ≤ times m (stretch C (precision t t))) (l : N M) :
    Thin (fun x => ¬ ∀ e L, Observer X L e → bounded T L x) l := by
  apply (discard_null (P:=fun e r => ¬bounded T (prices X e) r) ad (boundedD X f) l).sub
  intro x q
  apply Classical.byContradiction
  intro h
  apply q
  intro e L a
  obtain ⟨C,b⟩ := p e L a
  have y := costs_conull (C:=C) f a u w b
  rw [←a.unique] at y ⊢
  exact not_not.mp (fun z => h ⟨e,y,z⟩)
end MartinLR.Weighted
