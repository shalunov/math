import MartinLR.Recovery.JointLaw
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift

theorem moveD {A₀ B₀ X₀ Y₀ : Γ → Real M} (a : RV A A₀) (b : RV A B₀)
    (x : RV A X₀) (y : RV A Y₀) : D A (fun z => Move (A₀ z) (B₀ z) (X₀ z) (Y₀ z)) := by
  apply D.allN
  exact cellD a.up b.up x.up y.up (Num.norm (V.last A))

theorem pair_imageD {F : N M → Real M → Prop} (d : ChoiceDef M F) (r s : Real M) :
    ChoiceDef M (fun n => PairImage r s (F n)) := by
  intro Γ A n c u t
  apply D.exR
  apply D.exR
  let x := (RV.view (V.last A)).up
  let y := RV.view (V.last A.up)
  let a := evenD t.up.up
  let b := oddD t.up.up
  exact (moveD a b x (RV.const _)).and ((moveD a b y (RV.const _)).and
    (d u.up.up (x.join y)))

/-- Absolute continuity of the pair law for arbitrary internal thin
sets. This counts both expansions everywhere, also at boundaries. -/
theorem joint_thin (ad : AD M) (h : Separated i r s ∨ Separated i s r)
    (t : Thin P (cap i +ₙ S j)) : Thin (PairImage r s P) j := by
  obtain ⟨U,d,e⟩ := t
  let k := cap i +ₙ S j
  let T := fun n => stage U k n
  have l : nested (fun n => PairImage r s (T n)) := by
    rintro _ _ a _ ⟨x,y,u,v,w⟩
    exact ⟨x,y,u,v,stage_mono a _ w⟩
  have m : ChoiceDef M T := fun n x => stageD (RV.const _) (Num.const _) n x
  have v (n) : Thin (PairImage r s (T n)) (S j) :=
    joint_clopen h (stageR _ _ _) (stageL _ _ _) ⟨U,d,fun x q => stage_open x q⟩
  apply (Hidden.exhaustion ad (pair_imageD m r s) l v).sub
  rintro c ⟨x,y,u,w,f⟩
  obtain ⟨n,z⟩ := (covered ..).mp (e _ f)
  exact ⟨n,x,y,u,w,z⟩

theorem joint_ae (ad : AD M) (h : Separated i r s ∨ Separated i s r) (v : AE P) :
    AE (fun c => ∀ x y, Move (evenPart c) (oddPart c) x r →
      Move (evenPart c) (oddPart c) y s → P (join x y)) := by
  intro k
  apply (joint_thin (j:=k) ad h (v _)).sub
  intro c t
  apply Classical.byContradiction
  intro e
  exact t (fun x y a b => not_not.mp (fun u => e ⟨x,y,a,b,u⟩))
end Triangle
end MartinLR.Recovery
