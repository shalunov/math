import IU222Overshoot
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Likelihood
set_option maxHeartbeats 10000000
variable {G : M.obj} {T : N M → Real M → N M} {x r s E C : Real M}
    {n k m l b i j a : N M} {f : Fn M} {P Q : Real M → Prop} {X Y : Real M → Real M}

variable {U V R : N M → N M → Prop}

def Band (m : N M) (U : N M → N M → Prop) :=
  U 1 (S 1) ∨ U 1 (twice m) ∧ ¬U (S 1) m

theorem ProductFlip (p : ProductBounds U V R) : ProductBounds V U R := by
  intro a b c d e f
  rw [wt_comm a c,wt_comm b d]
  exact ⟨fun v u => (p _ _ _ _ _ _).1 u v,fun v u => (p _ _ _ _ _ _).2 u v⟩

theorem no_mix (w : eight M < m) (p : ProductBounds U V R)
    (u : ¬U 1 1) (h : U 1 (S 1)) (v : V 1 (twice m)) (t : ¬V (S 1) m)
    (r : Band (weighted m m) R) : False := by
  rcases r with a|⟨_,a⟩
  · have b := (p 1 1 (S 1) m 1 (S 1)).2 u t a
    rw [one_mul,wt_one,one_mul,wt_two] at b
    have q : four M = plus (S (1:N M)) (S 1) := by
      rw [four,show twice (1:N M) = S 1 by
        unfold twice; rw [show (1:N M) = S 0 from rfl,ps,p0]]; rfl
    rw [← q] at b
    exact nlt (ll b (show four M ≤ eight M from leP _ _)) w
  have b := (p 1 (S 1) 1 (twice m) (S 1) (weighted m m)).1 h v a
  rw [one_mul,one_mul,wt_two,wt_comm _ (S 1),wt_two] at b
  change weighted m m ≤ twice (twice (twice m)) at b
  rw [← times_eight,wt_comm (eight M)] at b
  exact nlt b (wt_strict (llt (zle _) w) w)

theorem band_lock (w : eight M < m) (p : ProductBounds U V R) (l : ¬U 1 1)
    (b : ¬V 1 1) (u : Band m U) (v : Band m V) (r : Band (weighted m m) R) :
    U 1 (S 1) ↔ V 1 (S 1) :=
  ⟨fun t => v.elim id fun z => (no_mix w p l t z.1 z.2 r).elim,
   fun t => u.elim id fun z => (no_mix w (ProductFlip p) b t z.1 z.2 r).elim⟩

end Likelihood
end IU222FO.Decode
