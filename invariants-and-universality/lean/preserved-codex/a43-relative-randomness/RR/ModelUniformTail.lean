import RR.ModelLawRate
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

variable {X Y : Real M → Real M} {a b d : N M} {E : Real M}

theorem sharpen (h : Discrepancy X Y b a) (e : stretch a n ≤ pow b) :
    Discrepancy X Y n 1 := by
  intro Z u v o k
  obtain ⟨l,F,H,p,y,q,z,t,g,w⟩ := h Z u v o (plus n k)
  refine ⟨l,F,H,p,y,q,z,cheaper t (leQ _ _),cheaper g (leQ _ _),?_⟩
  apply Debit.less (l:=b)
  rw [comm b] at w
  apply w.weaken
  rw [stretch_assoc,←plus_one,←plus_one (stretch 1 k),stretch_add]
  apply sum_mono
  · rw [stretch_swap (1 : N M)]
    exact stretch_mono _ e
  exact Reading.stretch_ge _ _

theorem distance_rate (h : Distance X Y b a) (e : stretch a n ≤ pow b) : Distance X Y n 1 :=
  ⟨sharpen h.1 e,sharpen h.2 e⟩

theorem past_budget (ad : AD M) (u : ChoiceDef M P) (t : ∀ i, Thin (P i) (ev i)) (k : N M) :
    Thin (fun x => ∃ i, k < i ∧ P i x) k := by
  let T := fun j => P (plus k (S j))
  have q : ChoiceDef M T := fun j x => u ((Num.const _).add j.s) x
  apply (thin_sum (k:=k) ad q (fun i => cheaper (t _) (leP _ _))).sub
  rintro x ⟨i,l,h⟩
  obtain ⟨j,w⟩ := apart (Sle.mpr l)
  rw [sp,←ps] at w
  rw [w] at h
  exact ⟨j,h⟩

theorem tail_code (ad : AD M) (h : ninth M ≤ b)
    (p : primaryWidth b ≤ d) (q : auxiliaryWidth b d ≤ e)
    (z : Bound E (S b)) (k : N M) :
    let G := residue (pow d) (pow e) E (S b)
    let A := moves (pow_pos d) (pow_pos e)
    ∃ U : Real M, Bound U k ∧ ∀ x, ¬OpenAt U k x → ∀ n, k < n →
      stretch (Trial.err A G n x) n ≤ pow (times n d) := by
  intro G a
  let X := fun n x => pow (times n d) ≤ stretch (Trial.err a G n x) n
  have u : ChoiceDef M X := fun n x => (powD (timesD n (Num.const d))).le
    (stretchD (Trial.errD a (residueR _ _ _ _) n x) n)
  obtain ⟨U,r,t⟩ := past_budget ad u (trial_tail h p q z) k
  exact ⟨U,r,fun x o n l => (total _ _).resolve_right
    (fun y => o (t x ⟨n,l,Or.inr y⟩))⟩

open Trial Path

/-- One exceptional code per requested accuracy. Outside it at the final
endpoint every longer depth and every path use the same program. -/
theorem uniform_tape (ad : AD M) (h : ninth M ≤ b)
    (p : primaryWidth b ≤ d) (q : auxiliaryWidth b d ≤ e)
    (z : Bound E (S b)) (k : N M) :
    let G := residue (pow d) (pow e) E (S b)
    let a := moves (pow_pos d) (pow_pos e)
    ∃ U : Real M, Bound U k ∧
      ∀ (c : Coins a.m) (i j : Op M) (g : Real M → Real M) (J : Bi M),
        Assembly.Simulation a d c i j g G J →
        ∃ R : Op M, Solves c i j R ∧
          Computes (Null M) (depth c) ∧
          Test (fun i x => hi (hi (hi i)) ≤
            score c R x (lo i) (lo (hi i)) (lo (hi (hi i)))) ∧
          ∀ x, G x → ∀ n, k < n → ∀ w l, labels w l (eight a.m) →
            ¬OpenAt U k (Path.act a.T w l x) →
            Distance (trial R (visible g x) n (Path.encode w l))
              (J (Path.act a.T w l x)) n 1 := by
  intro G a
  obtain ⟨U,t,y⟩ := tail_code ad h p q z k
  refine ⟨U,t,?_⟩
  rintro c i j g J ⟨R,f,g₁,g₂,_,_,w⟩
  exact ⟨R,f,g₁,g₂,fun x u n l w₁ l₁ v r =>
    distance_rate (w x u n w₁ l₁ v) (y _ r n l)⟩

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
