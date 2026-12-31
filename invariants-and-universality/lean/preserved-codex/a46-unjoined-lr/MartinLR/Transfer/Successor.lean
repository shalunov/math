import MartinLR.Transfer.Freeze
import RR.ModelColumns

/-! Successor defect under the actual resampling tower. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Consumer (splice splice_bit)
open MartinLR.Grid

namespace Successor
variable {n j t m h : N M} {P : N M → Prop} {E : Real M → Prop}
  {o : BitOrder M} {F : Real M → N M} {x y : Real M} {c : Coins m}

theorem coin_size (c : Coins m) : m = pow c.width :=
  (c.full.card (look_in _)).eq (level_count _)

theorem level_markov (c : Coins m) (v : Measured F) (g : Region M E)
    (test : ∀ x, E x → t ≤ F x) (l : Local c.width E) :
    t*size E c.width ≤ Energy.mass c F := by
  have d : Measured (fun x => t*ind E x) := fun x => timesD (Num.const _) (indM g x)
  have f (x) : t*ind E x ≤ F x := by
    by_cases p : E x
    · rw [ind,ite_eq_left p,←mul_eq,times_one]; exact test x p
    rw [ind,ite_eq_right p,←mul_eq,times_zero]; exact zle _
  rw [←ind_mass c g l]
  unfold Energy.mass
  rw [←sum_lmul t (measured_in c (indM g))]
  exact mass_mono c (F:=fun x => t*ind E x) d v f

theorem small (c : Coins m) (v : Measured F) (g : Region M E) (l : Local c.width E)
    (test : ∀ x, E x → t < F x)
    (price : stretch (Energy.mass c F) h ≤ m*t) :
    Thin E h := by
  apply RR.Internal.Reading.clopen_thin g l
  have e := ll (stretch_mono _ (level_markov c v g (t:=S t)
    (fun x q => Sle.mpr (test x q)) l)) price
  rw [←mul_eq,times_comm,←times_shift,times_comm,mul_eq] at e
  rw [←coin_size c]
  apply dropL (ltS.mpr (zle t))
  exact ll e (ll (.inl (times_comm _ _)) (mul_rle (le_of_lt (next _)) _))

theorem lane_back (j) (g : Region M E) (l : Local n E)
    (price : Thin (fun y => E (lane j y)) h) : Thin E h := by
  have v := refl (cp j n)
  have t := clopen_price (U:=fun y => E (lane j y))
    (fun y => g (laneD (Num.const _) y)) (lane_local j v l) price
  rw [lane_count j v g l,←times_shift,lane_total j v] at t
  have b : 0 < factor j n (cp j n) := by
    rcases casesN (factor j n (cp j n)) with z|⟨k,z⟩
    · have e := lane_total j v
      rw [z,times_zero] at e
      exact (ne_of_lt (pow_pos _) e.symm).elim
    rw [z]; exact ltS.mpr (zle _)
  exact RR.Internal.Reading.clopen_thin g l (dropR b t)

def prior (o : BitOrder M) (j i : N M) := o.lt (lo i) j
def through (o : BitOrder M) (j i : N M) := prior o j i ∨ lo i = j
theorem priorD (o : BitOrder M) (j) : LocalPred M (prior o j) :=
  fun i => o.definable i.lo (Num.const _)
theorem throughD (o : BitOrder M) (j) : LocalPred M (through o j) :=
  fun i => (priorD o j i).or (i.lo.eq (Num.const _))

def score (o : BitOrder M) (c : Coins m) (j : N M) (F : Real M → N M)
    (x y : Real M) := Schedule.score c (through o j) F (splice x y j)

theorem scoreD (c : Coins m) (o : BitOrder M) (j) (f : Measured F) (x) :
    Measured (score o c j F x) := by
  intro Γ A X y
  apply Schedule.scoreD c (throughD _ _) f
  let i := Num.norm (V.last A)
  exact FnV.tape (Num.cond (i.lo.eq (Num.const _)) (bitD y.up i.hi) (bitD (RV.const _) i))

theorem score_window (o : BitOrder M) (c : Coins m) (j) (x)
    (l : Window c.width F) : Window c.width (score o c j F x) := by
  intro a b e
  unfold score Schedule.score
  apply congrArg (Energy.mass c)
  funext y
  apply l
  intro i t
  have w : hi i ≤ i := by simpa only [full_pair] using cpR (lo i) (hi i)
  rw [fill_bit (throughD _ _),fill_bit (throughD _ _),splice_bit,splice_bit,e _ (llt w t)]

theorem sampled (o : BitOrder M) (c : Coins m) (j) (F : Real M → N M) (x y) :
    score o c j F x (lane j y) =
      Schedule.score c (through o j) F (fill (prior o j) x y) := by
  unfold score Schedule.score
  apply congrArg (Energy.mass c)
  funext z
  apply congrArg F
  apply Real.by_bit
  intro i
  rw [fill_bit (throughD _ _),fill_bit (throughD _ _),splice_bit,
    fill_bit (priorD _ _),lane_bit]
  by_cases v : through o j i
  · rw [ite_eq_left v,ite_eq_left v]
    rcases v with v|e
    · have w : lo i ≠ j := by intro z; unfold prior at v; rw [z] at v; exact o.ir j v
      rw [ite_eq_right w,ite_eq_left v]
    have w : ¬prior o j i := by intro z; unfold prior at z; rw [e] at z; exact o.ir j z
    rw [ite_eq_left e,ite_eq_right w,←e,full_pair]
  rw [ite_eq_right v,ite_eq_right v]

def Defect (o : BitOrder M) (c : Coins m) (j t h : N M) (F : Real M → N M)
    (x y : Real M) :=
  stretch (Schedule.score c (prior o j) F x) h ≤ t ∧ t < score o c j F x y

theorem defectR (o : BitOrder M) (c : Coins m) (j t h) (f : Measured F) (x) :
    Region M (Defect o c j t h F x) := fun y =>
  ((Num.const _).le (Num.const _)).and ((Num.const _).lt (scoreD c o j f x y))
theorem defectL (o : BitOrder M) (c : Coins m) (j t h) (l : Window c.width F) (x) :
    Local c.width (Defect o c j t h F x) :=
  fun _ _ e b => ⟨b.1,by rw [←score_window o c j x l _ _ e];exact b.2⟩

/-- The tower bound for the row at a successor, with a common
denominator for both resampled scores. -/
theorem row_price (o : BitOrder M) (c : Coins m) (j t h) (f : Measured F)
    (l : Window c.width F) (x) : Thin (Defect o c j t h F x) h := by
  let E := Defect o c j t h F x
  let G := fun y => Schedule.score c (through o j) F (fill (prior o j) x y)
  have z : Measured G := fun y => Schedule.scoreD c (throughD _ _) f
    (fillD (priorD _ _) (RV.const _) y)
  have e : (fun y => E (lane j y)) =
      fun y => stretch (Schedule.score c (prior o j) F x) h ≤ t ∧ t < G y := by
    funext y
    unfold E Defect G
    rw [sampled]
  apply lane_back j (defectR o c j t h f x) (defectL o c j t h l x)
  rw [e]
  by_cases b : stretch (Schedule.score c (prior o j) F x) h ≤ t
  · apply small c z _ _ (t:=t) (fun _ w => w.2)
    · change stretch (Schedule.score c (prior o j) (Schedule.score c (through o j) F) x) _ ≤ _
      rw [Schedule.tower c (priorD _ _) (throughD _ _) (fun _ => Or.inl) f l x,
        ←mul_eq,times_comm,←times_shift,times_comm]
      exact mul_lle _ b
    · exact fun y => ((Num.const _).le (Num.const _)).and ((Num.const _).lt (z y))
    intro a y u v
    refine ⟨b,?_⟩
    have w : G a = G y := by
      apply congrArg (Energy.mass c)
      funext r
      apply l
      intro i g
      rw [fill_bit (throughD _ _),fill_bit (throughD _ _),fill_bit (priorD _ _),
        fill_bit (priorD _ _),u _ g]
    rw [←w];exact v.2
  exact empty_price (fun _ v => b v.1) _

end Successor
end MartinLR.Transfer
