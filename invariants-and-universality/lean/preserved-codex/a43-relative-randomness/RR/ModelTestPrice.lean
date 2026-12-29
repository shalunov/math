import RR.ModelDebits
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

variable {U V₀ P₀ Q₀ : Real M → Prop} {b w t d l : N M}

theorem plus_one (k : N M) : plus k 1 = S k := by
  rw [show (1:N M) = S 0 from rfl,ps,p0]

theorem up_one {a x y : N M} (h : Debit n x y b a) :
    Debit n x y (S b) (plus a a) := by
  have v := h.more 1
  rwa [plus_one,show (1:N M) = S 0 from rfl,stretch_s,stretch_zero] at v

theorem down_one {a x y : N M} (h : Debit n x y (S b) (plus a a)) :
    Debit n x y b a := by
  apply Debit.less (l:=1)
  rwa [plus_one,show (1:N M) = S 0 from rfl,stretch_s,stretch_zero]

def boost (r : N M) := S (S (S r))

theorem slack_eight (d k : N M) :
    plus (plus (plus 1 1) (S (stretch d (boost k)))) (plus 1 1) ≤
    stretch (S (stretch d k)) (eighth M) := by
  have w : S (stretch d k) = plus (stretch d k) 1 := (plus_one _).symm
  have g : plus k (eighth M) = boost k := by rw [eighth,ps,ps,plus_one]; rfl
  rw [w,stretch_add,←stretch_assoc,g,←plus_one (stretch d (boost k)),
    comm (plus 1 1),add_assoc,add_assoc]
  apply monoR
  simp only [eighth,show (1:N M) = S 0 from rfl,stretch_s,stretch_zero,ps,p0]
  repeat' apply monoS
  exact zle _

theorem price_compare (p : Price U V₀ b d)
    (a : Region M P₀) (c : Local n P₀) (e : Region M Q₀) (f : Local n Q₀)
    (l : Thin (fun x => P₀ x ∧ ¬U x) (boost (plus b k)))
    (r : Thin (fun x => V₀ x ∧ ¬Q₀ x) (boost (plus b k))) :
    Debit n (size P₀ n) (size Q₀ n) (plus b k) (S (stretch d k)) := by
  obtain ⟨m,P,Q,u,x,v,y,s,t,z⟩ := p (boost k)
  have eq : plus b (boost k) = boost (plus b k) := by simp only [boost,ps]
  rw [eq] at s t z
  have l' : Thin (fun a => P₀ a ∧ ¬P a) (S (S (plus b k))) := by
    apply (l.either s).sub
    intro j h
    by_cases i : U j
    · exact .inr ⟨i,h.2⟩
    exact .inl ⟨h.1,i⟩
  have r' : Thin (fun a => Q a ∧ ¬Q₀ a) (S (S (plus b k))) := by
    apply (t.either r).sub
    intro j h
    by_cases i : V₀ j
    · exact .inr ⟨i,h.2⟩
    exact .inl ⟨h.1,i⟩
  have j := up_one (compare a u (c.upward (leP n m)) (x.upward (leQ n m)) l')
  have g := up_one (compare v e (y.upward (leQ n m)) (f.upward (leP n m)) r')
  have q := ((j.combine (relevel u v x y z (leQ n m))).combine g).weaken (slack_eight d k)
  simp only [eighth,show (1:N M) = S 0 from rfl,stretch_s,stretch_zero] at q
  apply descend (m:=m) a e c f
  exact down_one (down_one (down_one q))

end Shift
end Lottery
end Listing
end RR.Internal
