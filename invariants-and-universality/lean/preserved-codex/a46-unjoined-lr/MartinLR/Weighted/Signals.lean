import MartinLR.Weighted.Cutoff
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
variable {R E U V₀ : Fn M} {d₀ k₀ j₀ : N M}
local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩

theorem third (a : x < ev (plus y z)) (l : eight z ≤ x) :
    x ≤ times (three M) y := by
  rw [three,timesS,timesS,times_comm 1,times_one]
  apply (total x _).resolve_right
  intro h
  have v : six z ≤ x :=
    ll (sum_mono (refl _) (leP _ _)) l
  have r := sum_mono (sum_mono (le_of_lt h) (le_of_lt h)) v
  have t := llt (sum_mono (sum_mono (le_of_lt a) (le_of_lt a)) (refl _))
    (strictR _ a)
  apply nlt _ t
  apply ll _ r
  left
  unfold six ev
  ac_rfl

theorem Cell.signal (c : Cell R V₀ U E n k₀ d₀)
    (a : aboveHalf U n j₀ k₀ d₀ w) :
    pow d₀ ≤ times (three M) (score V₀ n j₀ k₀ w) := by
  have u : Inside (fun g => entry U n j₀ g w) := Family.col (entryD c.approxIn n j₀) _
  have v : Inside (fun g => entry V₀ n j₀ g w) := Family.col (entryD c.majorIn n j₀) _
  have b : score U n j₀ k₀ w ≤ plus (score V₀ n j₀ k₀ w) (sigma k₀ E) := by
    unfold score
    rw [←sigma_add v c.errorIn]
    apply sigma_mono u (inside_add v c.errorIn)
    intro g h
    unfold entry
    split
    · rw [times_one,times_one]
      exact c.upper _ h
    rw [times_zero]
    exact zle _
  exact third (tll a.2 (sum_mono b b)) c.accurate

variable {F : Process M}

def atTape (F : Process M) (x : Real M) : Fn M := fun g => F g x
def projected (c : Coins m) (F : Process M) (i : N M) (x : Real M) : Fn M :=
  fun g => cond c (F g) i x
def topWeight (F : Process M) (n j k w : N M) (x : Real M) :=
  score (atTape F x) n j k w

theorem tapeIn (f : Scalar F) (x : Real M) : Inside (atTape F x) :=
  graph_exists (f (Num.norm (V.root M)) (RV.const x))

theorem topScalar (f : Scalar F) (n j k : N M) : Scalar (topWeight F n j k) := by
  intro Γ A i y h v
  let g := Num.norm (V.last A)
  exact sigmaD (F:=fun z g => entry (atTape F (y z)) n j g (i z)) (Num.const _)
    (timesD (f g v.up) (Num.cond (p:=fun z : Γ × M.obj => top n j (asN M z.2) (i z.1))
      ((levelD (Num.const _) h.up).and ((g.look h.up).le (Num.const _))) (Num.const _) (Num.const _)))

theorem topWindow (f : Scalar F) (a : ∀ g, g < k₀ → Window h (F g))
    (n j w : N M) : Window h (topWeight F n j k₀ w) := by
  intro x y b
  apply sigma_eq (Family.col (entryD (tapeIn f x) n j) _) (Family.col (entryD (tapeIn f y) n j) _)
  intro g l
  unfold entry atTape
  rw [a g l _ _ b]

theorem top_projection (c : Coins m) (f : Scalar F) (n j k w i : N M) (x : Real M) :
    cond c (topWeight F n j k w) i x = score (projected c F i x) n j k w := by
  let Y := fun g y => entry (atTape F (patch i x y)) n j g w
  have d : Scalar Y := by
    intro Γ A a r u v
    exact timesD (f u (patchD (Num.const i) (RV.const x) v))
      (Num.cond (p:=fun z => top n j (a z) w)
        ((levelD (Num.const n) (Num.const w)).and ((u.look (Num.const _)).le (Num.const _)))
        (Num.const _) (Num.const _))
  change Energy.mass c (partialSum Y k) = _
  rw [mass_sum c d]
  apply congrArg (sigma k)
  funext g
  unfold Y entry
  split
  · simp only [times_one]
    rfl
  simp only [times_zero]
  exact times_zero _

end MartinLR.Weighted
