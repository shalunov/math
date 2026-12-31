import Directed.MixedDigits
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000

def observed (f : Fn M) (i : N M) (X : Real M) (j m : N M) :=
  overlap f j i (viewAt f j i X) X m

def Flat (f : Fn M) (i : N M) (X : Real M) (m b : N M) :=
  ∃ n, ∀ j, n ≤ j →
    near b (observed f i X j m) (observed f i X j (plus m (S b)))

def Decided (f : Fn M) (i : N M) (X : Real M) (m b : N M) :=
  Strong f i X m (S b) ∨ Flat f i X m b

theorem mode_eventually (q : Decided f i X m b₀) :
    ∃ n, ∀ j, n ≤ j → eitherMode b₀ (observed f i X j m)
      (observed f i X j (plus m (S b₀))) := by
  rcases q with ⟨n,h⟩|⟨n,h⟩
  · exact ⟨n,fun j v => .inl (h j v)⟩
  exact ⟨n,fun j v => .inr (h j v)⟩

theorem adjacent (h : Inside f) (a : S 1 ≤ b₀)
    (l : Decided f i X m b₀) (y : Decided f i X (plus m (S b₀)) b₀)
    (u : Decided f i X m (plus b₀ (S b₀))) :
    Strong f i X m (S b₀) ↔ Strong f i X (plus m (S b₀)) (S b₀) := by
  obtain ⟨n,p⟩ := mode_eventually l
  obtain ⟨r,q⟩ := mode_eventually y
  obtain ⟨s,v⟩ := mode_eventually u
  let H := plus n (plus r s)
  have e (j) (b : H ≤ j) :
      wins f i j (viewAt f j i X) X m (S b₀) ↔
      wins f i j (viewAt f j i X) X (plus m (S b₀)) (S b₀) := by
    have t := ll (leQ _ _) b
    have o := v j (ll (leQ _ _) t)
    rw [←sp,←add_assoc] at o
    exact consistent a (overlap_mono h j i _ X (leP _ _))
      (overlap_mono h j i _ X (leP _ _)) (p j (ll (leP _ _) b))
      (q j (ll (leP _ _) t)) o
  constructor
  · rintro ⟨t,w⟩
    exact ⟨plus H t,fun j l => (e j (ll (leP _ _) l)).mp (w j (ll (leQ _ _) l))⟩
  rintro ⟨t,w⟩
  exact ⟨plus H t,fun j l => (e j (ll (leP _ _) l)).mpr (w j (ll (leQ _ _) l))⟩

/-- The double-width systems start respectively at the first and
second single digit. All three use the same observation tables. -/
def Three (f : Fn M) (i : N M) (X : Real M) (b : N M) :=
  ∃ s, ∀ n, s ≤ n →
    Decided f i X (times n (S b)) b ∧
    Decided f i X (times (ev n) (S b)) (plus b (S b)) ∧
    Decided f i X (times (S (ev n)) (S b)) (plus b (S b))

theorem join_pairs (h : Inside f) (a : S 1 ≤ b₀) (u : Three f i X b₀) :
    ∃ t, ∀ n, t ≤ n →
      Decided f i X (times n (S b₀)) b₀ ∧
      (Strong f i X (times n (S b₀)) (S b₀) ↔ Strong f i X (times (S n) (S b₀)) (S b₀)) := by
  obtain ⟨s,v⟩ := u
  refine ⟨ev s,fun n l => ?_⟩
  have r := ll (leP _ _) l
  have p := (v n r).1
  have q := (v (S n) (ll r (le_of_lt (next _)))).1
  rw [timesS] at q ⊢
  refine ⟨p,adjacent h a p q ?_⟩
  rcases parity n with ⟨j,rfl|rfl⟩
  · have w : s ≤ j := (total _ _).resolve_right fun t =>
      nlt l (tll (strictR j t) (monoL _ (le_of_lt t)))
    exact (v j w).2.1
  have w : s ≤ j := (total _ _).resolve_right fun t => by
    have y : ev (S j) ≤ ev s := sum_mono (Sle.mpr t) (Sle.mpr t)
    rw [evS] at y
    exact nlt l (Sle.mp y)
  exact (v j w).2.2

end Predictor

end Directed
