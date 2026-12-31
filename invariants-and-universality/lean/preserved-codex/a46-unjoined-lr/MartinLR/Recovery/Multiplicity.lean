import MartinLR.Recovery.Inverse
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

def cap (i : N M) := cp (S (ev (joint (pow i)))) (ev (joint (pow i)))

def index (n c h w : N M) :=
  cp (offset (front n w) (front n c) h) (offset (hidden n w) (hidden n c) h)

theorem indexD {I : Γ → N M} (n c h : N M) (w : Num A I) :
    Num A (fun z => index n c h (I z)) :=
  (((frontD n w).add (Num.const _)).cut (Num.const _)).cp
    (((hiddenD n w).add (Num.const _)).cut (Num.const _))

theorem pair_index (h : Separated i r s ∨ Separated i s r) (l : i ≤ n)
    (u : Admissible r s n L R X) (v : Admissible r s n L R Y) :
    index n Y (joint (pow i)) X < cap i := by
  have a := pair_close h l u v
  have b := pair_close h l v u
  apply cp_lt
  apply llt (sum_mono (offset_bound a.1 b.1) (offset_bound a.2 b.2))
  rw [sp]
  exact next _

theorem pair_inj (h : Separated i r s ∨ Separated i s r) (l : i ≤ n)
    (u : Admissible r s n L R X) (v : Admissible r s n L R Y) (t : Admissible r s n L R Z)
    (e : index n Z (joint (pow i)) X = index n Z (joint (pow i)) Y) : X = Y := by
  have a := pair_close h l t u
  have b := pair_close h l t v
  obtain ⟨p,q⟩ := cp_inj e
  apply canonical_agree u.1 v.1
  simpa only [join_parts] using inter_agree (rank_eq_agree (offset_inj a.1 b.1 p))
    (rank_eq_agree (offset_inj a.2 b.2 q))

/-- A single internal bound on the number of coefficient words sending
the two candidates into any given pair of output cells, independent of
the output precision n once the two rows are separated. -/
theorem multiplicity (h : Separated i r s ∨ Separated i s r) (l : i ≤ n) (L R : N M) :
    count (Admissible r s n L R) ≤ cap i := by
  let P := Admissible r s n L R
  by_cases e : ∃ w, P w
  case neg =>
    rw [show count (Admissible r s n L R) = 0 from
      (Card.zero (P:=P) (fun w t => e ⟨w,t⟩)).value]
    exact zle _
  obtain ⟨z,p⟩ := e
  obtain ⟨q,f⟩ := finite_level (admissibleD r s n L R) (n:=ev n) (fun _ v => v.1)
  have t (w) (u : w < count P) : P (val M q w) := (f.2 _).mpr ⟨w,u,rfl⟩
  let g := fun w => index n z (joint (pow i)) (val M q w)
  have c : Inside g := graph_exists (indexD n z (joint (pow i))
    (Num.val (V.const q) (Num.norm (V.root M))))
  exact pigeon (m:=count P) c (fun w u => pair_index h l (t w u) p)
    (fun w y u v e => f.1 w y u v (pair_inj h l (t w u) (t y v) p e))
end Triangle
end MartinLR.Recovery
