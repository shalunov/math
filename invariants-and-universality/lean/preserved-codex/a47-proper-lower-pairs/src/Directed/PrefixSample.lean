import Directed.RestrictedIdeal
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

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

theorem price_after (d : Region M E) (l : Local n E) (t : Thin E k) (X : Real M) (m : N M) :
    Thin (fun y => Agree X y m ∧ E (Exit.tail y m)) (plus k m) := by
  let B₀ := fun y => Agree X y m ∧ E (Exit.tail y m)
  have p : Region M B₀ := fun y => (agreeD (RV.const _) y (Num.const _)).and
    (d (Exit.tailD y (Num.const _)))
  have u : Local (plus m n) B₀ :=
    fun x y h q => ⟨fun i v => (q.1 _ v).trans (h _ (tll v (leP _ _))),
      l _ _ (Exit.tail_agree h) q.2⟩
  have a : Inside (Exit.suffix m n) := graph_exists
    (cylD (Exit.tailD (sampleD (Num.norm (V.root M))) (Num.const _)) (Num.const _))
  have b : size B₀ (plus m n) ≤ size E n := by
    apply (size_card p _).le (size_card d _) a
    · rintro _ ⟨r,rfl,_,h⟩
      exact ⟨_,Exit.suffix_word _ _ _,h⟩
    rintro _ _ ⟨x,rfl,g,_⟩ ⟨y,rfl,v,_⟩ eq
    rw [Exit.suffix_word,Exit.suffix_word] at eq
    exact cyl_eq (Exit.reassemble g v (agreeCyl (by rw [eq]; exact own _ _)))
  apply Reading.clopen_thin p u
  rw [stretch_assoc,pow,comm m n,stretch_assoc,comm n m]
  exact stretch_mono _ (ll (stretch_mono _ b) (clopen_price d l t))

theorem forget_after (d : Region M E) (X : Real M) (m n k : N M)
    (p : ∀ y, Agree X y m → Thin (fun z => Agree y z (plus m n) ∧ E z) (plus k (plus m n))) :
    Thin (fun z => Agree X z m ∧ E z) (plus k m) := by
  let L₀ := fun i => ∀ l, plus l i = n → ∀ y, Agree X y m →
    Thin (fun z => Agree y z (plus m l) ∧ E z) (plus k (plus m l))
  have a : LocalPred M L₀ := by
    intro Γ A _ i
    apply D.allN
    let l := Num.norm (V.last A)
    apply ((l.add i.up).eq (Num.const n)).imp
    apply allR
    let y := RV.view (V.last A.up)
    apply (agreeD (RV.const _) y (Num.const _)).imp
    let t := (Num.const m).add l.up
    apply coverD ((Num.const _).add t)
    let z := RV.view (V.last A.up.up.up)
    exact (agreeD y.up.up z t.up.up).and (d z)
  have b : L₀ 0 := by
    intro l e
    rw [p0] at e
    subst l
    exact p
  have c (i) (q : L₀ i) : L₀ (S i) := by
    intro l e y h
    rw [ps,←sp] at e
    have r := q _ e
    rw [ps,ps] at r
    have g : Agree X (Energy.flip (plus m l) y) m := by
      intro j v
      rw [Energy.flip_bit,ite_eq_right (ne_of_lt (tll v (leP _ _)))]
      exact h _ v
    exact ((r y h).either (r _ g)).sub fun z f =>
      (branch_cases f.1).imp (fun w => ⟨w,f.2⟩) (fun w => ⟨w,f.2⟩)
  have t := D.ind (r:=L₀) (a (Num.norm (V.root M))) b c n 0 (by rw [comm,p0]) X (fun _ _ => rfl)
  rwa [p0] at t

end Observation

end Directed
