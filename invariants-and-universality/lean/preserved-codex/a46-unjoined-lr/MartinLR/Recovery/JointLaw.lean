import MartinLR.Recovery.Multiplicity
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

def PairEdge (r s : Real M) (n w : N M) :=
  Admissible r s n (front n w) (hidden n w)

theorem pair_edgeD (r s : Real M) (n : N M) : SeqDef M (PairEdge r s n) :=
  fun t w => (IU821FO.levelD (Num.const _) w).and
    ((boxD (Num.const _) (frontD n w) (hiddenD n w) (frontD n t) (Num.const _)).and
      (boxD (Num.const _) (frontD n w) (hiddenD n w) (hiddenD n t) (Num.const _)))

def PairImage (r s : Real M) (P : Real M → Prop) (c : Real M) :=
  ∃ x y, Move (evenPart c) (oddPart c) x r ∧ Move (evenPart c) (oddPart c) y s ∧ P (join x y)

theorem edge_of_pair (n : N M) (u : Move (evenPart c) (oddPart c) x r)
    (v : Move (evenPart c) (oddPart c) y s) :
    PairEdge r s n (Cyl (join x y) (ev n)) (Cyl c (ev n)) := by
  obtain ⟨p,q⟩ := split_agree (agreeCyl (sample_mem (Cyl (join x y) (ev n))))
  obtain ⟨a,b⟩ := split_agree (agreeCyl (sample_mem (Cyl c (ev n))))
  unfold PairEdge Admissible front hidden
  rw [←rank_agree p,←rank_agree q,←rank_agree a,←rank_agree b,even_join,odd_join]
  exact ⟨⟨c,rfl⟩,u n,v n⟩

theorem joint_clopen (h : Separated i r s ∨ Separated i s r)
    (d : Region M P) (l : Local n P) (t : Thin P (cap i +ₙ j)) :
    Thin (PairImage r s P) j := by
  let k := i +ₙ n
  have e : Local (ev k) P := fun _ _ b => l _ _ (b.mono (ll (leQ ..) (leP ..)))
  have g := clopen_price d e t
  obtain ⟨p,y⟩ := size_card d (ev k)
  let F := fun a => PairEdge r s k (val M p a)
  have v : SeqDef M F := fun a b => pair_edgeD _ _ _ (Num.val (V.const _) a) b
  have b (a w) (f : F a w) : Level (ev k) w := f.1
  let B := Rows F (size P (ev k))
  let Q := fun c => B (Cyl c (ev k))
  have u : Region M Q := fun c => SeqDef.rows v (Num.const _) (cylD c (Num.const _))
  have z : Local (ev k) Q := by
    intro x y p f
    unfold Q
    rw [←cyl_eq p]
    exact f
  have w : size Q (ev k) ≤ count B := by
    apply (size_card u _).subset (rows_card v b _)
    rintro _ ⟨a,rfl,f⟩
    exact f
  have bound (a) : count (F a) ≤ pow (cap i) :=
    ll (multiplicity h (leP i n) _ _) (le_of_lt (depth_large _))
  have q : Thin Q j := by
    apply clopen_thin u z
    apply ll (stretch_mono j (ll w (row_bound v b bound _)))
    rwa [←stretch_assoc]
  apply q.sub
  rintro c ⟨x,y',v₁,v₂,v₃⟩
  obtain ⟨a,a',b'⟩ := (y.2 (Cyl (join x y') (ev k))).mp ⟨_,rfl,v₃⟩
  exact ⟨a,a',show PairEdge r s k (val M p a) _ from b'.symm ▸ edge_of_pair k v₁ v₂⟩
end Triangle
end MartinLR.Recovery
