import MartinLR.Recovery.Surjection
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

variable {a : Real M}

theorem constant_tail (x : Real M) (h : ∀ j, n ≤ j → bit r j = k) : TLe r x := by
  apply ((Check.lt ident (kon n)).choose (samplePC (kon (Cyl r n)) ident) (kon k)).cong
  intro i
  split
  · exact (agreeCyl (sample_mem _) i ‹_›).symm
  exact (h i ((split_lt _ _).resolve_left ‹_›)).symm

theorem rank_later (p : rank r i < rank s i) (q : i ≤ j) : rank r j < rank s j :=
  (total _ _).resolve_left fun e => nlt (rank_before q e) p

theorem not_adjacent (p : rank r i < rank s i)
    (h : MartinLof x r ∨ MartinLof x s) :
    ∃ j, S (rank r j) < rank s j := by
  apply Classical.byContradiction
  intro z
  have u (j) (q : i ≤ j) : rank s j = S (rank r j) :=
    anti ((total _ _).resolve_right fun e => z ⟨j,e⟩) (Sle.mpr (rank_later p q))
  have tail (j) (q : i ≤ j) : bit r j = 1 ∧ bit s j = 0 := by
    have w := u (S j) (ll q (le_of_lt (next _)))
    have t : ev (S (rank r j)) = S (S (ev (rank r j))) := by unfold ev;rw [ps,sp]
    rw [rank_next,rank_next,appendBit,appendBit,u j q,t] at w
    constructor
    · apply (FirstJump.Minima.Internal.bit_cases r j).resolve_left
      intro e
      rw [ite_eq_left e] at w
      split at w
      · exact ne_of_lt (next _) w.symm
      exact ne_of_lt (trans (next _) (next _)) w.symm
    apply Classical.byContradiction
    intro v
    rw [ite_eq_right v] at w
    split at w
    · exact ne_of_lt (trans (next _) (next _)) w.symm
    exact ne_of_lt (next _) w.symm
  exact h.elim (fun a => random_not_le a (constant_tail x (n:=i) (k:=1)
    (fun _ q => (tail _ q).1))) (fun a => random_not_le a (constant_tail x (n:=i) (k:=0)
      (fun _ q => (tail _ q).2)))

theorem twice_next (k : N M) : ev (S k) = S (S (ev k)) := by unfold ev;rw [ps,sp]

theorem wide (v : S (rank r j) < rank s j) :
    S (S (S (S (rank r (S (S j)))))) ≤ rank s (S (S j)) := by
  have l := evlt v
  rw [twice_next] at l
  have g := tll l (rank_interval s j).1
  have t := llt (monoS (monoS (rank_interval r j).2)) g
  have h := evlt t
  rw [twice_next,twice_next] at h
  exact ll (monoS (monoS (monoS (monoS (rank_interval r (S j)).2))))
    (le_of_lt (tll h (rank_interval s _).1))

theorem no_reverse (d : Move a b y r) (e : Move a b z s)
    (h : MartinLof x r ∨ MartinLof x s) (v : ∀ n, rank z n ≤ rank y n) (n : N M) :
    rank s n ≤ rank r n := by
  apply (total _ _).resolve_right
  intro p
  obtain ⟨j,t⟩ := not_adjacent p h
  let l := S (S j)
  exact nlt (v l) (box_order (pow_pos l) (le_of_lt (rank_bound a l))
    (le_of_lt (rank_bound b l)) (rank_bound s l) (d l) (e l) (wide t))

theorem rank_lex (h : ∀ n, rank r n ≤ rank s n) : LexLE r s := by
  intro i a v
  specialize h (S i)
  rw [rank_next,rank_next,appendBit,appendBit,rank_agree a,v,ite_eq_right nz] at h
  apply (FirstJump.Minima.Internal.bit_cases s i).resolve_left
  intro q
  rw [ite_eq_left q] at h
  exact nlt h (next _)

theorem move_functional (d : Move a b r s) (e : Move a b y s) (h : MartinLof x r) :
    r = y := by
  have q (j) : rank r j ≤ S (S (rank y j)) ∧ rank y j ≤ S (S (rank r j)) := by
    exact ⟨box_near (pow_pos j) (le_of_lt (rank_bound a j)) (le_of_lt (rank_bound b j))
      (rank_bound s j) (d j) (e j),box_near (pow_pos j) (le_of_lt (rank_bound a j))
        (le_of_lt (rank_bound b j)) (rank_bound s j) (e j) (d j)⟩
  have f (n) : rank r n = rank y n := by
    apply anti
    · apply (total _ _).resolve_right
      intro t
      obtain ⟨j,u⟩ := not_adjacent t (.inr h)
      exact nlt (ll (q _).1 (le_of_lt (next _))) (Sle.mp (wide u))
    apply (total _ _).resolve_right
    intro t
    obtain ⟨j,u⟩ := not_adjacent t (.inl h)
    exact nlt (ll (q _).2 (le_of_lt (next _))) (Sle.mp (wide u))
  exact Real.by_bit fun i => rank_eq_agree (f _) _ (next i)

theorem move_injective (d : Move a b y r) (e : Move a b y s) (h : MartinLof x r) : r = s :=
  Real.by_bit fun i => rank_eq_agree (anti
    (no_reverse e d (.inr h) (fun _ => refl _) _)
    (no_reverse d e (.inl h) (fun _ => refl _) _)) i (next i)

theorem lift_reflects (a b x : Real M) (R : Real M → Real M → Prop) :
    Reflects (Blocks LexLE R) x (Lift a b) := by
  intro m z r s v u h k t
  obtain ⟨d,p⟩ := (lift_join ..).mp h
  obtain ⟨e,q⟩ := (lift_join ..).mp k
  have y : MartinLof x (evenPart m) := (vanLambalgen.mp
    (show MartinLof x (join (evenPart m) (oddPart m)) by rwa [join_parts])).1
  have w : MartinLof x (evenPart z) := (vanLambalgen.mp
    (show MartinLof x (join (evenPart z) (oddPart z)) by rwa [join_parts])).1
  refine ⟨rank_lex (no_reverse e d (.inr w) (lex_rank t.1)),?_⟩
  intro a'
  rw [a'] at d
  rw [←p,←q]
  exact t.2 (move_functional d e y)
end Triangle
end MartinLR.Recovery
