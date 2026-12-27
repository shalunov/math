import IU222ReserveBound
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

open IU863.Labels.Walsh Lean.Grind.OrderedRing
open Switch (nweight)
set_option maxHeartbeats 9000000
variable {W₀ : N M → N M → Real M → N M}

open Likelihood

open Switch (prodN prod0 prodS prodD)
variable {t u₀ : N M}

def favorable (P : Real M → Prop) (X Y : Real M → Real M) (d t : N M) (r : Real M) :=
  ∀ i, t ≤ i → cold P X Y 0 d i r ∧
    Part P X Y (X r) (Y r) (baseAt 0 d i) d 1 (twice (pow d))

def ticket (P : Real M → Prop) (X Y : Real M → Real M) (d t z : N M) (r : Real M)
    (i : N M) :=
  if i < t then cubeScale z else gross (pow d) z (actual P X Y 0 d z i r)

theorem ticket_in (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (d t z : N M) (r : Real M) : Inside (ticket P X Y d t z r) := by
  let i := Num.norm (V.root M)
  exact graph_exists (Num.cond (i.lt (Num.const _)) (Num.const _)
    (weightedD (weightedD (Num.const _) (actualD p x y 0 d (Num.const _) i (RV.const _)))
      (Num.const _)))

theorem active_pos (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (l : 0 < z) (b : favorable P X Y d t r) (h : t ≤ i) :
    0 < actual P X Y 0 d z i r := by
  apply (zle _).resolve_left
  intro u
  apply actual_upper p x y 0 d z i r
  apply above_down (b i h).2 l
  rw [← u,wt_zero]; exact zle _

theorem gross_pos (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (l : 0 < z) (b : favorable P X Y d t r) (i : N M) :
    0 < prodN (ticket P X Y d t z r) i := by
  have e := ticket_in p x y d t z r
  refine D.ind (r:=fun i => 0 < prodN (ticket P X Y d t z r) i)
    ((Num.const _).lt (prodD (FnV.fixed e) (Num.norm (V.root _)))) ?_ ?_ i
  · rw [prod0 e]; exact next _
  intro j v
  rw [prodS e]; apply wt_positive v
  unfold ticket; split
  · exact wt_positive l (wt_positive l l)
  next h =>
    exact wt_positive (wt_positive (pow_pos _) (active_pos p x y l b
      ((split_lt _ _).resolve_left h))) (wt_positive l l)

theorem gross_start (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (d t z : N M) (r : Real M) :
    prodN (ticket P X Y d t z r) t = expN (cubeScale z) t :=
  Switch.prod_congr (ticket_in p x y d t z r) (graph_exists (Num.const _))
    (fun _ l => by rw [ticket,ite_eq_left l])

theorem fitted (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g)
    (l : 0 < z) (b : favorable P X Y d t r) (v : P r)
    (a₀ : ¬crossed P X Y d g a t z m r) :
    fit (pow d) z (tally (booked P X Y 0 d g z) m r)
      (prodN (ticket P X Y d t z r) m) (capital P X Y d g a t z m r) := by
  have u := ticket_in p x y d t z r
  have h : Indices M (booked P X Y 0 d g z) := fun i r => bookedD p x y 0 w (Num.const _) i r
  let C := capital P X Y d g a t z
  let F := fun i => fit (pow d) z (tally (booked P X Y 0 d g z) i r)
      (prodN (ticket P X Y d t z r) i) (C i r)
  refine D.ind (r:=fun i => i ≤ m → F i) ?_ ?_ ?_ m (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (fitD (Num.const _) (Num.const _)
      (tallyD h i (RV.const _)) (prodD (FnV.fixed u) i) (capD p x y w a t z i (RV.const _)))
  · intro _; unfold F C; rw [tally_zero h,prod0 u,cap0 p x y w]; exact fit_start _ _
  intro i ih s
  have k : i ≤ m := .inr (Sle.mp s)
  have n : ¬quota z a i ≤ C i r := fun e => a₀ (crossed_mono p x y w ⟨v,e⟩ k)
  unfold F C at *
  rw [tally_s h,prodS u,capS p x y w,wager]
  rcases split_lt i t with f|f
  · rw [ite_eq_left (Or.inl f),ticket,ite_eq_left f]
    exact fit_rest (ih k) _ _
  have j := (b i f).1
  rw [ite_eq_right (not_or.mpr ⟨nlt f,n⟩),ticket,ite_eq_right (nlt f),booked,ite_eq_left j]
  exact fit_gain (ih k) l (pow_pos _) (rank_spec p x y (digitTests x) _ z _ r).2 _

end Stopping
end IU222FO.Decode
