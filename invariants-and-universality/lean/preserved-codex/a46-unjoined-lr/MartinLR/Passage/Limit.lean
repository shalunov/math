import MartinLR.Passage.Conull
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

variable {F G : Process M} {T : Rows M} {r : Real M}
theorem bounded.pays (d : bounded T L r) (a : Observer X L e)
    (f : rowCodes T) (g : Scalar F)
    (u : ∀ s t, s ≤ t → ∀ i x, T s i x ≤ T t i x)
    (v : ∀ i, ∃ t, F i r ≤ T t i r) : paid F L r := by
  obtain ⟨C,b⟩ := d
  refine ⟨C,fun h s => ?_⟩
  let P := fun i t => F i r ≤ T t i r
  have z : SeqDef M P := fun i t => (g i (RV.const r)).le (f t i (RV.const r))
  obtain ⟨t,l⟩ := simultaneous z h (fun i _ => v i)
    (fun i s t p h => ll h (u s t p i r))
  exact ll (cheaper_bill g (f.atTime t) a r l s) (b t h s)

theorem simultaneous_limit (ad : AD M) (X : Real M) (f : rowCodes T) (g : Scalar F)
    (u : ∀ s t, s ≤ t → ∀ i x, T s i x ≤ T t i x)
    (w : ∀ t i, i < t → Window t (T t i))
    (v : ∀ i x, ∃ t, F i x ≤ T t i x)
    (p : ∀ e L, Observer X L e → ∃ C, ∀ t, ∃ m, ∃ c : Coins m, t ≤ c.width ∧
        Energy.mass c (bill (T t) L t t) ≤ times m (stretch C (precision t t))) (l : N M) :
    Thin (fun x => ¬simultaneousPaid X F x) l :=
  (all_observers ad X f u w p l).sub fun x b h =>
    b (fun e L a => (h e L a).pays a f g u (fun i => v i x))

def together (F G : Process M) (i : N M) (r : Real M) := plus (F i r) (G i r)
theorem togetherD (f : Scalar F) (g : Scalar G) : Scalar (together F G) :=
  fun i r => (f i r).add (g i r)

theorem bill_together (f : Scalar F) (g : Scalar G) (a : Observer X L e)
    (h s : N M) (r : Real M) :
    bill (together F G) L h s r = plus (bill F L h s r) (bill G L h s r) := by
  change sigma _ _ = plus (sigma _ _) (sigma _ _)
  rw [←sigma_add (chargedIn f a _ _ r) (chargedIn g a _ _ r)]
  apply congrArg (sigma h)
  funext i
  unfold charged padded together scale
  rw [times_add,add_times]

theorem paid.add (u : paid F L r) (v : paid G L r) (f : Scalar F) (g : Scalar G)
    (a : Observer X L e) : paid (together F G) L r := by
  obtain ⟨C,b⟩ := u
  obtain ⟨D,c⟩ := v
  refine ⟨plus C D,fun h s => ?_⟩
  rw [bill_together f g a,stretch_add]
  exact sum_mono (b _ _) (c _ _)

theorem paid.mono (u : paid G L r) (f : Scalar F) (g : Scalar G)
    (a : Observer X L e) (v : ∀ i, F i r ≤ G i r) : paid F L r := by
  obtain ⟨C,b⟩ := u
  exact ⟨C,fun h s => ll (cheaper_bill f g a r (fun i _ => v i) s) (b _ _)⟩

def whole (C i : N M) (_ : Real M) := stretch C (ev i)
theorem wholeD (C : N M) : Scalar (whole C) :=
  fun i _ => stretchD (Num.const C) (i.add i)

theorem whole_paid (a : Observer X L e) (C : N M) (r : Real M) :
    paid (whole C) L r := by
  refine ⟨C,fun h s => ?_⟩
  have v : Inside (fun i => L r i s) := ((a.semi r).comp.read ident (kon _)).1
  rw [price_target,←power_right]
  apply ll _ (left_mono _ ((a.semi r).bound h s))
  rw [←sigma_times _ v]
  apply sigma_mono (chargedIn (wholeD C) a _ _ r) (mult_in v _)
  intro i b
  obtain ⟨j,y⟩ := apart (le_of_lt b)
  left
  unfold charged weights padded scale whole
  rw [power_left,←stretch_assoc,y,cut_plus,ev,ev,ev,add_swap]

/-- Any internally finite initial segment may be replaced before taking
the simultaneous estimate, even when the end of the segment depends on r. -/
theorem paid.eventually (u : paid G L r) (f : Scalar F) (g : Scalar G)
    (a : Observer X L e) (v : ∀ i, l ≤ i → F i r ≤ G i r) : paid F L r := by
  obtain ⟨C,b⟩ := finite_bound (tapeIn f r) l
  apply (u.add (whole_paid a C r) g (wholeD C) a).mono f (togetherD g (wholeD C)) a
  intro i
  rcases total l i with y|y
  · exact ll (v i y) (leP _ _)
  have t : C ≤ stretch C (ev i) := by
    rw [←power_right]
    have d := left_mono C (Sle.mpr (pow_pos (ev i)))
    rwa [show S (0:N M) = 1 from rfl,times_one] at d
  exact ll (ll (b i y) t) (leQ _ _)

end MartinLR.Weighted
