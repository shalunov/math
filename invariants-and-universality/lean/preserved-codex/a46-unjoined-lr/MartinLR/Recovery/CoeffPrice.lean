import MartinLR.Recovery.QueryChoice
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open FirstJump Signed Triangle
open FirstJump.Coding.Internal (Clock vd Later)
variable {E : Real M} {C β τ μ g : Real M → Real M} {f h : Real M} {l e : N M}
variable {Φ : Real M → M.obj} {Y₀ : Real M → Prop} {o : AddressOrder M}

variable {p b d : N M}

open FirstJump.Coding.Internal (GridDef)
open Listing.Lottery.Shift
open FirstJump.Majorants.Internal (Event Live tests baseWord)
variable {R t : Real M} {m q : N M}

variable {L : N M}

theorem word_swap (ad : AD M) (a : ProjectionData Φ o Y₀ E i g β C τ μ)
    (v : Triangle.table m L c = some w) (q : Move (evenPart c) (oddPart c) y r)
    (x h : Real M) (n k : N M) :
    AE fun z => AE fun t => atCoeff E β C i n k m L x r h c t →
      jointLimit E β C i (S n) x c h (join y (conditioned w z)) t := by
  let P := fun t z => atCoeff E β C i n k m L x r h c t →
      jointLimit E β C i (S n) x c h (join y (conditioned w z)) t
  let e := strong_clock a.grid.internal
  have b : BiRegion M P := by
    intro Γ A I J t z
    let r₀ := (RV.const c).join (evenD t)
    let u := Coding.Internal.vD (FnV.fixed e.inside) (RV.const x) r₀
    exact (acceptedD a e x r h n k m L r₀ (oddD t)).imp
      (eventD E _ (a.source.bases.graph u) (a.source.charts.graph u)
        (insertD (RV.const h) ((RV.const y).join (conditionedD (Num.const w) z))) (oddD t))
  have f (t) : AE (P t) := by
    by_cases u : atCoeff E β C i n k m L x r h c t
    · exact (word_event u v q).mono fun _ h _ => h
    exact fun j => empty_price (fun _ b => b fun l => (u l).elim) j
  exact ae_swap ad b (fun j => empty_price (fun _ v => v (f _)) j)

def costPower (b : N M) := jointPower (S (S b))

theorem coeff_price (ad : AD M) (a : ProjectionData Φ o Y₀ E i g β C τ μ)
    (v : Thin (part false (Triangle.Trial r k (Triangle.table m L) (fun y =>
      ¬SmallMeans (data C i) d (S n) (costPower b) h y)) c) (FirstJump.Internal.Shifted.two M))
    (x : Real M) : Thin (atCoeff E β C i n k m L x r h c) b := by
  by_cases u : ∃ t, atCoeff E β C i n k m L x r h c t
  · obtain ⟨t,z⟩ := u
    obtain ⟨w,g,w₀⟩ := coeff_word z
    obtain ⟨y,q⟩ := move_total (evenPart c) (oddPart c) r
    obtain ⟨s,e,l⟩ := query_choice v g w₀ q (word_swap ad a g q x h n k)
    have j := joint_limit_price (b:=S b) ad a l x c
    exact (j.either (e (S b))).sub fun _ h => or_iff_not_imp_right.mpr
      fun t => not_not.mp t h
  exact empty_price (fun t z => u ⟨t,z⟩) _

end MartinLR.Recovery.Hidden
