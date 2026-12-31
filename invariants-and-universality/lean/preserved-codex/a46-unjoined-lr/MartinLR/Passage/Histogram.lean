import MartinLR.Passage.Returns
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

variable {G : Real M → N M} {E : Real M → Prop} {k₀ : N M}
def labeled (E : Real M → Prop) (G : Real M → N M) (g : N M) (x : Real M) := E x ∧ g = G x
def outcome (E : Real M → Prop) (G : Real M → N M) (g : N M) :=
  ind (labeled E G g)
def histogram (c : Coins m) (E : Real M → Prop) (G : Real M → N M)
    (l : N M) (x : Real M) (g : N M) := cond c (outcome E G g) l x

def scaledHist (c : Coins m) (E : Real M → Prop) (G : Real M → N M)
    (l : N M) (x : Real M) (d g : N M) := stretch (histogram c E G l x g) d

theorem outcomeD (v : Region M E) (u : Measured G) : Scalar (outcome E G) := by
  intro Γ A i x b r
  unfold outcome ind
  apply Num.cond _ (Num.const 1) (Num.const 0)
  exact (v r).and (b.eq (u r))

theorem histIn (c : Coins m) (v : Region M E) (u : Measured G) (l : N M) (x : Real M) :
    Inside (histogram c E G l x) := by
  let Y := fun i y => outcome E G i (patch l x y)
  have z : Scalar Y := fun i y => outcomeD v u i (patchD (Num.const _) (RV.const _) y)
  exact mass_terms c z

theorem exact_stat (v : Region M E) (u : Measured G) (z : Inside a)
    (b : ∀ x, E x → G x < k₀) (x : Real M) :
    sigma k₀ (fun g => times (a g) (outcome E G g x)) = if E x then a (G x) else 0 := by
  have f : Inside (fun g => times (a g) (outcome E G g x)) :=
    graph_exists (timesD ((FnV.fixed z).call (Num.norm (V.root M)))
      (outcomeD v u (Num.norm (V.root M)) (RV.const x)))
  have p := singleton_sigma (w:=G x) f k₀ (fun j n => by
    unfold outcome ind
    rw [ite_eq_right (fun h => n h.2),times_zero])
  by_cases h : E x
  · have q := summand f (b x h)
    have t := anti p q
    rw [ite_eq_left h,t,outcome,ind,ite_eq_left (show labeled E G (G x) x from ⟨h,rfl⟩),times_one]
  rw [outcome,ind,ite_eq_right (fun e => h e.1),times_zero] at p
  rw [ite_eq_right h]
  exact anti p (zle _)

theorem hist_stat (c : Coins m) (v : Region M E) (u : Measured G) (z : Inside a)
    (b : ∀ x, E x → G x < k₀) (l : N M) (x : Real M) :
    sigma k₀ (fun g => times (a g) (histogram c E G l x g)) =
      cond c (fun y => if E y then a (G y) else 0) l x := by
  let Y := fun i y => outcome E G i (patch l x y)
  let V₁ := fun i => scale (a i) (Y i)
  have d : Scalar Y := fun i y => outcomeD v u i (patchD (Num.const _) (RV.const _) y)
  have f : Scalar V₁ := fun i y => timesD ((FnV.fixed z).call i) (d i y)
  have j : (fun g => times (a g) (histogram c E G l x g)) = (fun i => Energy.mass c (V₁ i)) :=
    funext fun i => (times_mass c (a i) (d.row i)).symm
  rw [j,←mass_sum c f,Energy.cond]
  exact congrArg (Energy.mass c) (funext fun y => exact_stat v u z b (patch l x y))

theorem hist_size (c : Coins m) (v : Region M E) (u : Measured G)
    (b : ∀ x, E x → G x < k₀) (l : N M) (x : Real M) (d : N M) :
    sigma k₀ (scaledHist c E G l x d) = stretch (cond c (ind E) l x) d := by
  have h := hist_stat c v u (inside_const 1) b l x
  simp only [times_comm 1,times_one] at h
  unfold scaledHist
  rw [sigma_scale _ (histIn c v u l x),h]
  rfl

theorem hist_fee (c : Coins m) (v : Region M E) (u : Measured G)
    (b : ∀ x, E x → G x < k₀) (l w : N M) (x : Real M) (d : N M) :
    expected (scaledHist c E G l x d) k₀ w =
      stretch (cond c (fun y => if E y then look (G y) w else 0) l x) d := by
  have a : Inside (fun g => look g w) :=
    graph_exists ((Num.norm (V.root M)).look (Num.const _))
  rw [←hist_stat c v u a b]
  change _ = stretch (sigma k₀ (fee (histogram c E G l x) w)) d
  rw [←sigma_scale _ (feeIn (histIn c v u l x) w)]
  apply congrArg (sigma k₀)
  funext g
  unfold fee scaledHist
  rw [times_comm,times_shift,times_comm]

end MartinLR.Weighted
