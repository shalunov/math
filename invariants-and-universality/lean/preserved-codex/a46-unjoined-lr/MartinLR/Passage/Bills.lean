import MartinLR.Passage.Programs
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

variable {F G : Process M} {T : Rows M}
def bill (F : Process M) (L : Real M → Table M) (h s : N M) :=
  partialSum (charged (padded F h) (weights L s)) h
def precision (h s : N M) := plus (ev h) s
def paid (F : Process M) (L : Real M → Table M) (r : Real M) :=
  ∃ C, ∀ h s, bill F L h s r ≤ stretch C (precision h s)
def bounded (T : Rows M) (L : Real M → Table M) (r : Real M) :=
  ∃ C, ∀ t h s, bill (T t) L h s r ≤ stretch C (precision h s)

theorem price_target (C h s : N M) :
    stretch C (precision h s) = stretch (stretch C (ev h)) s :=
  stretch_assoc _ _ _

theorem chargedIn (f : Scalar F) (a : Observer X L e) (h s : N M) (r : Real M) :
    Inside (fun i => charged (padded F h) (weights L s) i r) :=
  graph_exists (chargeD (paddedD f _) (a.measurable s) (Num.norm (V.root M)) (RV.const r))

theorem billM (f : Scalar F) (a : Observer X L e) (h s : N M) :
    Measured (bill F L h s) :=
  Scalar.row (sumD (chargeD (paddedD f _) (a.measurable s))) h

theorem billW (f : Scalar F) (a : Observer X L e) (h s : N M)
    (b : h ≤ t) (v : ∀ i, i < h → Window t (F i)) :
    Window t (bill F L h s) := by
  intro x y d
  apply sigma_eq (chargedIn f a _ _ x) (chargedIn f a _ _ y)
  intro i l
  have z : L x i s = L y i s := a.prior s i x y (d.mono (le_of_lt (tll l b)))
  simp only [charged,padded,scale,weights,v i l x y d,z]

theorem cheaper_bill (f : Scalar F) (g : Scalar G) (a : Observer X L e) (r : Real M)
    (b : ∀ i, i < h → F i r ≤ G i r) (s : N M) :
    bill F L h s r ≤ bill G L h s r := by
  apply sigma_mono (chargedIn f a h s r) (chargedIn g a h s r)
  exact fun i u => Grid.scaled_mono (left_mono _ (b i u)) _

theorem bill_stage (f : Scalar F) (a : Observer X L e) (r : Real M)
    (u : s ≤ t) (b : bill F L h t r ≤ stretch C (precision h t)) :
    bill F L h s r ≤ stretch C (precision h s) := by
  apply cancel_stretch (n:=t)
  rw [price_target,stretch_swap]
  rw [price_target] at b
  apply ll _ (stretch_mono _ b)
  change stretch (sigma _ _) t ≤ stretch (sigma _ _) s
  rw [←sigma_scale _ (chargedIn f a h s r),←sigma_scale _ (chargedIn f a h t r)]
  apply sigma_mono (scale_inside _ (chargedIn f a h s r)) (scale_inside _ (chargedIn f a h t r))
  intro i _
  unfold charged weights
  rw [times_comm,times_comm (padded _ _ _ _) (L _ _ t),←times_shift,←times_shift]
  exact Grid.scaled_mono ((a.semi r).rise i s t u) _

theorem bill_horizon (f : Scalar F) (a : Observer X L e) (r : Real M) (v : h ≤ t)
    (b : bill F L t s r ≤ stretch C (precision t s)) :
    bill F L h s r ≤ stretch C (precision h s) := by
  obtain ⟨j,z⟩ := apart v
  apply cancel_stretch (n:=ev j)
  have e : stretch (stretch C (precision h s)) (ev j) = stretch C (precision t s) := by
    rw [price_target,stretch_swap _ s,←stretch_assoc C (ev h),z,price_target,ev,ev,ev,add_swap]
  rw [e]
  apply ll _ b
  apply ll _ (sigma_grow (chargedIn f a t s r) v)
  change stretch (sigma _ _) (ev j) ≤ _
  rw [←sigma_scale _ (chargedIn f a h s r)]
  apply sigma_mono (scale_inside _ (chargedIn f a h s r)) (chargedIn f a t s r)
  intro i g
  obtain ⟨k,d⟩ := apart (le_of_lt g)
  left
  unfold charged padded scale
  rw [power_left,power_left,←times_shift,←stretch_assoc,z,d,add_assoc,cut_plus,cut_plus,ev,ev,ev,add_swap]

theorem billD (X : Real M) (a : rowCodes T) {E I H S₀ : Γ → N M} {R : Γ → Real M}
    (e : Num A E) (i : Num A I) (h : Num A H) (s : Num A S₀) (r : RV A R) :
    Num A (fun z => bill (T (I z)) (prices X (E z)) (H z) (S₀ z) (R z)) := by
  let g := Num.norm (V.last A)
  let q := h.up.cut g
  exact sigmaD (F:=fun z j => charged (padded (T (I z)) (H z))
    (weights (prices X (E z)) (S₀ z)) j (R z)) h (timesD (timesD (powD (q.add q))
      (a i.up g r.up)) (priceD X e.up r.up g s.up))

theorem boundedD (X : Real M) (a : rowCodes T) :
    ChoiceDef M (fun e r => ¬bounded T (prices X e) r) := by
  intro Γ A i r e y
  apply D.neg
  apply D.exN
  apply D.allN
  apply D.allN
  apply D.allN
  let c := (Num.norm (V.last A)).up.up.up
  let t := (Num.norm (V.last A.up)).up.up
  let h := (Num.norm (V.last A.up.up)).up
  let s := Num.norm (V.last A.up.up.up)
  exact (billD X a e.up.up.up.up t h s y.up.up.up.up).le (stretchD c ((h.add h).add s))

end MartinLR.Weighted
