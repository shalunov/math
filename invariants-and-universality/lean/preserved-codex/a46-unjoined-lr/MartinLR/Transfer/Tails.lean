import MartinLR.Transfer.Predict
import RR.ModelCubeCompact
import RR.ModelContract

/-! The fixed-input exceptional set, with all five indices internal.
The loss for the draw index is paid from the exponent of the required
number of predictions. The number of children never occurs. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace Prediction

variable {I R H J : Γ → N M} {X P Q : Γ → Real M}

def five (M : Model.{u}) : N M := S (S (S (S 1)))
def scale (i r h : N M) := plus (plus (plus i r) h) (ev (five M))
def four (s : N M) := ev (ev s)
def draws (s : N M) := pow (four s)
def quota (s : N M) := pow (cut (six s) (five M))

theorem scaleD (i : Num A I) (r : Num A R) (h : Num A H) :
    Num A (fun z => scale (I z) (R z) (H z)) :=
  ((i.add r).add h).add (Num.const _)
theorem drawsD (s : Num A I) : Num A (fun z => draws (I z)) :=
  stretchD (Num.const _) ((s.add s).add (s.add s))
theorem quotaD (s : Num A I) : Num A (fun z => quota (I z)) :=
  stretchD (Num.const _) ((sixD s).cut (Num.const _))

theorem allowance (i r h d : N M) (l : d < draws (scale i r h)) :
    plus (plus (plus (ev i) (S r)) (S h)) (S d) ≤ quota (scale i r h) := by
  let s := scale i r h
  have a := zle i
  have b := zle r
  have c := zle h
  have u := zle (1 : N M)
  have y : plus (plus (ev i) (S r)) (S h) ≤ four s := by
    simp only [s,scale,five,four,ev,succ_add,plus_eq]; grind
  have v : plus (five M) (S (four s)) ≤ six s := by
    simp only [s,scale,five,four,six,three,ev,succ_add,plus_eq]; grind
  have t : S (four s) ≤ cut (six s) (five M) := by
    apply drop_add (a:=five M)
    rw [cut_eq (ll (leP _ _) v)]
    exact v
  apply ll _ (RR.Internal.Radius.pow_mono t)
  rw [pow,stretch_s]
  exact sum_mono (ll y (le_of_lt (RR.Internal.Cubical.depth_large _))) (Sle.mpr l)

def Draw (p q : Real M) (i r h d : N M) (x : Real M) :=
  d < draws (scale i r h) ∧
  Win (lane d p) (lane d q) (quota (scale i r h)) x
def Width (p q : Real M) (i r h : N M) (x : Real M) :=
  ∃ d, Draw (lane h p) (lane h q) i r h d x
def Rate (p q : Real M) (i r : N M) (x : Real M) :=
  ∃ h, Width (lane r p) (lane r q) i r h x
def Group (p q : Real M) (i : N M) (x : Real M) :=
  ∃ r, Rate (lane i p) (lane i q) i r x
def Late (p q : Real M) (x : Real M) :=
  ∀ k, ∃ i, k < i ∧ Group p q i x
def Exceptional (p q x : Real M) := ∃ e, Late (lane e p) (lane e q) x

theorem drawD (p : RV A P) (q : RV A Q) (i : Num A I) (r : Num A R) (h : Num A H)
    (d : Num A J) (x : RV A X) :
    D A (fun z => Draw (P z) (Q z) (I z) (R z) (H z) (J z) (X z)) :=
  (d.lt (drawsD (scaleD i r h))).and
    (winD (laneD d p) (laneD d q) (quotaD (scaleD i r h)) x)
theorem widthD (p : RV A P) (q : RV A Q) (i : Num A I) (r : Num A R) (h : Num A H)
    (x : RV A X) : D A (fun z => Width (P z) (Q z) (I z) (R z) (H z) (X z)) := by
  apply D.exN
  exact drawD (laneD h p).up (laneD h q).up i.up r.up h.up (Num.norm (V.last _)) x.up
theorem rateD (p : RV A P) (q : RV A Q) (i : Num A I) (r : Num A R) (x : RV A X) :
    D A (fun z => Rate (P z) (Q z) (I z) (R z) (X z)) := by
  apply D.exN
  exact widthD (laneD r p).up (laneD r q).up i.up r.up (Num.norm (V.last _)) x.up
theorem groupD (p : RV A P) (q : RV A Q) (i : Num A I) (x : RV A X) :
    D A (fun z => Group (P z) (Q z) (I z) (X z)) := by
  apply D.exN
  exact rateD (laneD i p).up (laneD i q).up i.up (Num.norm (V.last _)) x.up
theorem lateD (p : RV A P) (q : RV A Q) (x : RV A X) :
    D A (fun z => Late (P z) (Q z) (X z)) := by
  apply D.allN
  apply D.exN
  let i := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.lt i).and (groupD p.up.up q.up.up i x.up.up)

theorem width_thin (ad : AD M) (p q : Real M) (i r h : N M) :
    Thin (Width p q i r h) (plus (plus (ev i) (S r)) (S h)) := by
  apply thin_sum (F:=Draw (lane h p) (lane h q) i r h) ad
    (fun d x => drawD (RV.const _) (RV.const _) (Num.const _) (Num.const _) (Num.const _) d x)
  intro d
  by_cases l : d < draws (scale i r h)
  · exact (cheaper (win_thin _ _ _) (allowance i r h d l)).sub fun _ g => g.2
  exact empty_price (fun _ g => l g.1) _
theorem rate_thin (ad : AD M) (p q : Real M) (i r : N M) :
    Thin (Rate p q i r) (plus (ev i) (S r)) :=
  thin_sum (F:=Width (lane r p) (lane r q) i r) ad
    (fun h x => widthD (RV.const _) (RV.const _) (Num.const _) (Num.const _) h x)
    (width_thin ad _ _ _ _)
theorem group_thin (ad : AD M) (p q : Real M) (i : N M) :
    Thin (Group p q i) (ev i) :=
  thin_sum (F:=Rate (lane i p) (lane i q) i) ad
    (fun r x => rateD (RV.const _) (RV.const _) (Num.const _) r x)
    (rate_thin ad _ _ _)
theorem late_null (ad : AD M) (p q : Real M) (k : N M) :
    Thin (Late p q) k :=
  (Energy.past_budget (P:=Group p q) ad
    (fun i x => groupD (RV.const _) (RV.const _) i x) (group_thin ad p q) k).sub
    (fun _ h => h k)

/-- One null set for the entire model-countable family of guesses. -/
theorem exceptional_null (ad : AD M) (p q : Real M) (k : N M) :
    Thin (Exceptional p q) k :=
  thin_sum (F:=fun e => Late (lane e p) (lane e q)) ad
    (fun e x => lateD (laneD e (RV.const _)) (laneD e (RV.const _)) x)
    (fun _ => late_null ad _ _ _)

end Prediction
end MartinLR.Transfer

