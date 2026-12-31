import MartinLR.Recovery.Reflection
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
variable {a : Real M}

def front (n w : N M) := rank (evenPart (sample w)) n
def hidden (n w : N M) := rank (oddPart (sample w)) n
def edge (a b : Real M) (n i j : N M) :=
  Level (ev n) j ∧
  Box (pow n) (rank a n) (rank b n) (front n j) (front n i) ∧ hidden n j = hidden n i

theorem frontD {i : Γ → N M} (n : N M) (h : Num A i) :
    Num A (fun t => front n (i t)) := rankD (evenD (sampleD h)) (Num.const _)

theorem hiddenD {i : Γ → N M} (n : N M) (h : Num A i) :
    Num A (fun t => hidden n (i t)) := rankD (oddD (sampleD h)) (Num.const _)

theorem edgeD (a b : Real M) (n : N M) : SeqDef M (edge a b n) := by
  intro Γ A i j f g
  exact (IU821FO.levelD (Num.const _) g).and ((boxD (Num.const _) (Num.const _)
    (Num.const _) (frontD n g) (frontD n f)).and ((hiddenD n g).eq (hiddenD n f)))

theorem edge_three (a b : Real M) (n w : N M) : count (edge a b n w) ≤ S (S 1) := by
  let P := edge a b n w
  have d : LocalPred M P := SeqDef.row (edgeD a b n) w
  by_cases u : ∃ i, P i
  case neg =>
    rw [show count (edge a b n w) = 0 from (Card.zero (P:=P) (fun i h => u ⟨i,h⟩)).value]
    exact zle _
  let G := fun j => ∃ i, P i ∧ front n i = j
  have g : LocalPred M G := by
    intro Γ A i h
    apply D.exN
    let k := Num.norm (V.last A)
    exact (d k).and ((frontD n k).eq h.up)
  obtain ⟨z,pz⟩ := u
  obtain ⟨L,⟨r,pr,er⟩,v⟩ :=
    Machine.least (P:=G) (g (Num.norm (V.root M))) ⟨_,z,pz,rfl⟩
  have low (i) (t : P i) : L ≤ front n i :=
    (total _ _).resolve_right fun o => v _ o ⟨i,t,rfl⟩
  have high (i) (t : P i) : front n i ≤ S (S L) := by
    rw [←er]
    exact box_near (pow_pos n) (le_of_lt (rank_bound a n)) (le_of_lt (rank_bound b n))
      (rank_bound (evenPart (sample w)) n) t.2.1 pr.2.1
  obtain ⟨p,h⟩ := finite_level d (n:=ev n) (fun _ t => t.1)
  have has (i) (l : i < count P) : P (val M p i) := (h.2 _).mpr ⟨i,l,rfl⟩
  let f := fun i => IU823FO.cut (front n (val M p i)) L
  have c : Inside f := graph_exists
    ((frontD n (Num.val (V.const p) (Num.norm (V.root M)))).cut (Num.const _))
  have e (i) (t : i < count P) : L +ₙ f i = front n (val M p i) := fill (low _ (has i t))
  apply pigeon (m:=count P) c
  · intro i t
    apply ltS.mpr
    apply drop_add (a:=L)
    rw [e i t,ps,show (1:N M) = S 0 from rfl,ps,p0]
    exact high _ (has i t)
  intro i j t s q
  apply h.1 _ _ t s
  have l := has i t
  have m := has j s
  apply canonical_agree l.1 m.1
  have a' := (e i t).symm.trans ((congrArg (plus L) q).trans (e j s))
  simpa only [join_parts] using inter_agree (rank_eq_agree a')
    (rank_eq_agree (l.2.2.trans m.2.2.symm))
end Triangle
end MartinLR.Recovery
