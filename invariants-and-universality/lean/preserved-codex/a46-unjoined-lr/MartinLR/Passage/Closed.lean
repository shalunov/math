import MartinLR.Passage.Payment
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 600
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

variable {H : Reports M} {P : Return M} {k₀ d₀ : N M}
def lost (H : Reports M) (P : Return M) (B : Real M) (k : N M)
    (L : Real M → Table M) (D t : N M) (r : Real M) :=
  Reading.leftIn B k r ∧ overdraw (earlyB H P k) L D t r

theorem overdraw_up (a : Tables H) (P : Return M) (v : Observer X L e) (B : Real M)
    (k D : N M) : nested (lost H P B k L D) :=
  fun l x h => ⟨h.1,losses_nested (a.earlyBD P k) v (earlyB_mono H P k) D l x h.2⟩

theorem lossD (a : Tables H) (P : Return M) (v : Observer X L e) (B : Real M)
    (k D : N M) : ChoiceDef M (lost H P B k L D) :=
  fun j x => (Reading.leftR B k x).and (overdrawD (a.earlyBD P k) v D j x)

theorem lossO (a : Tables H) (P : Return M) (v : Observer X L e) (B : Real M)
    (k D t : N M) : Overt (lost H P B k L D t) := by
  intro x b
  refine ⟨plus k t,fun y h => ⟨Reading.leftL _ _ _ _ (h.mono (leP _ _)) b.1,?_⟩⟩
  have w := billW (rowCodes.atTime (a.earlyBD P k) t) v t t (refl _)
    (fun i _ => a.earlyBW P k t i)
  unfold overdraw
  rw [←w _ _ (h.mono (leQ _ _))]
  exact b.2

def reserve (C e l : N M) := twenty (pow (plus (stretch C (S e)) (S l)))
theorem Presentation.loss (p : Presentation B X P H C) (a : Tables H)
    (v : Observer X L e) (d : NearStage B 0 (plus (S 1) (S l)) k₀)
    (t : N M) (y : k₀ ≤ t) :
    Thin (lost H P B k₀ L (reserve C e l) t) l := by
  obtain ⟨m,c,G,u,q⟩ := p t
  apply ((small_leaks c d (ll y u.large)).either (u.spent_small v (S l))).sub
  intro r b
  by_cases s : ever c k₀ (leaks c B k₀) r
  · exact .inl s
  exact .inr ((total _ _).resolve_left fun z => nlt (u.protect a q v b.1 s z) b.2)

/-- No uniform bound on the success times is needed. The finite
termination cutoff t goes to infinity together with the price stage
and summation horizon. Failure contributes zero throughout. -/
theorem Presentation.rank_null (p : Presentation B X P H C) (a : Tables H)
    (v : Observer X L e) (l : N M) :
    Thin (fun x => ¬OpenAt B 0 x ∧ ¬paid (finalB H P) L x) l := by
  obtain ⟨k,d⟩ := near_stage B 0 (plus (S 1) (S l))
  let Z := reserve C e l
  have u : nested (lost H P B k L Z) := overdraw_up a P v B k Z
  have b (t : N M) : Thin (lost H P B k L Z t) l :=
    (p.loss a v d (plus k t) (leP k t)).sub (u (leQ k t))
  apply (union_price (lossD a P v B k Z) u (lossO a P v B k Z) b).sub
  rintro x ⟨g,w⟩
  apply Classical.byContradiction
  intro q
  apply w
  apply a.finishes (l:=k) P v
  refine ⟨Z,fun t h s => ?_⟩
  exact increasing_loss (a.earlyBD P k) v (earlyB_mono H P k) x
    (leP t (plus h s)) (ll (leP h s) (leQ t _)) (ll (leQ h s) (leQ t _))
    ((total _ _).resolve_right (fun j => q ⟨plus t (plus h s),(fun a => g (stage_open _ a)),j⟩))

theorem paidD (X : Real M) {F : Process M} (f : Scalar F) :
    ChoiceDef M (fun e x => ¬paid F (prices X e) x) := by
  intro Γ A i r e y
  have b : rowCodes (M:=M) (fun _ => F) := fun _ n t => f n t
  apply (boundedD (T:=fun _ => F) X b e y).congr
  intro q
  apply not_congr
  constructor
  · rintro ⟨c,t⟩
    exact ⟨c,t 0⟩
  rintro ⟨c,t⟩
  exact ⟨c,fun _ => t⟩

theorem ranks_conull (ad : AD M) (p : Presentation B X P H C) (a : Tables H) (l : N M) :
    Thin (fun x => ¬OpenAt B 0 x ∧ ¬simultaneousPaid X (finalB H P) x) l := by
  let E := fun e x => ¬OpenAt B 0 x ∧ ¬paid (finalB H P) (prices X e) x
  have d : ChoiceDef M E := fun i r =>
    ((openR B 0 r).neg).and (paidD X (a.finalBD P) i r)
  apply (discard_null (P:=E) ad d l).sub
  rintro x ⟨h,q⟩
  apply Classical.byContradiction
  intro y
  apply q
  intro e L v
  have n := p.rank_null a v
  rw [←v.unique] at n ⊢
  exact not_not.mp fun z => y ⟨e,n,h,z⟩

end MartinLR.Weighted
