import Directed.LotteryPlay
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

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}

def loss (f : Fn M) (Y : Real M) (i : N M) (X : Real M) :=
  ¬panel (answer f X i) Y

theorem lossD (h : Inside f) (Y : Real M) : ChoiceDef M (loss f Y) :=
  fun i x => (panelD ((answerD h x).call i) (RV.const Y)).neg

theorem live_cost (Y : Real M) (n m : N M) (X : Real M)
    (u : ∀ x, Agree X x m → state f x n = s) (v : hi s = m)
    (p : legal n (ask f X n)) :
    Thin (fun z => Agree X z m ∧ loss f Y n z) (plus (S (S n)) m) := by
  let l := ask f X n
  have a : Thin (misses l Y) (S (S n)) :=
    Reading.clopen_thin (missesR _ _) (missesL _ _) (le_of_lt (p Y))
  apply (price_after (missesR _ _) (missesL _ _) a X m).sub
  rintro z ⟨b,c⟩
  refine ⟨b,?_⟩
  unfold loss answer reply at c
  rw [u z b,v] at c
  unfold misses l ask
  rw [u X (fun _ _ => rfl)]
  exact c

def limitAt (f : Fn M) (Y : Real M) (n i : N M) :=
  ∀ X s, (∀ x, Agree X x (hi s) → state f x i = s) →
    Thin (fun z => Agree X z (hi s) ∧ loss f Y n z) (plus (S (S n)) (hi s))

theorem limitD (h : Inside f) (Y : Real M) (n : N M) (a : Num A p) :
    D A (fun z => limitAt f Y n (p z)) := by
  apply allR
  apply D.allN
  let x := (RV.view (V.last A)).up
  let s := Num.norm (V.last A.up)
  apply D.imp
  · apply allR
    let y := RV.view (V.last A.up.up)
    exact (agreeD x.up y s.hi.up).imp ((stateD h y a.up.up.up).eq s.up)
  apply coverD ((Num.const _).add s.hi)
  let z := RV.view (V.last A.up.up.up)
  exact (agreeD x.up.up z s.hi.up.up).and (lossD h Y (Num.const n) z)

theorem limit_down (h : Inside f) (p : limitAt f Y n (S i)) :
    limitAt f Y n i := by
  intro X s a
  apply forget_after (fun x => lossD h Y (Num.const n) x) X (hi s) (lo (menu f i s))
  intro y b
  let u := evolve f y i s
  have e : hi u = plus (hi s) (lo (menu f i s)) := hi_cp _ _
  have c (z) (v : Agree y z (hi u)) : state f z (S i) = u := by
    rw [e] at v
    have t : Agree X z (hi s) := fun j w => (b _ w).trans (v _ (tll w (leP _ _)))
    rw [advance h,a z t]
    unfold u evolve reply draw
    rw [cyl_eq (Exit.tail_agree v)]
  have r := p y u c
  rwa [e] at r

/-- A round drawn from the first unused bits has the budget of its
own lottery, even when both the lottery and its depth are adaptive. -/
theorem adaptive_cost (h : Inside f) (p : ∀ X i, legal i (ask f X i)) (Y : Real M) (n : N M) :
    Thin (loss f Y n) (S (S n)) := by
  let R₀ := fun k => ∀ i, plus i k = n → limitAt f Y n i
  have d : LocalPred M R₀ := by
    intro Γ A _ j
    apply D.allN
    let i := Num.norm (V.last A)
    exact ((i.add j.up).eq (Num.const n)).imp (limitD h Y n i)
  have v : R₀ 0 := by
    intro i e
    rw [p0] at e
    subst i
    exact fun X s b => live_cost Y _ _ X b rfl (p X _)
  have w (k) (q : R₀ k) : R₀ (S k) := by
    intro i e
    rw [ps,←sp] at e
    exact limit_down h (q _ e)
  have t := D.ind (r:=R₀) (d (Num.norm (V.root M))) v w n 0 (by rw [comm,p0])
    (blank M) (cp 0 0) (fun x _ => initial h x)
  rw [hi_cp,p0] at t
  exact t.sub fun _ z => ⟨fun j u => (lt0 _ u).elim,z⟩

end Game

end Observation

end Directed
