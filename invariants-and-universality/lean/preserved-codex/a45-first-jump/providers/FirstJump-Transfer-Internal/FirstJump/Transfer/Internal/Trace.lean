import FirstJump.Transfer.Internal.Provider

/-! Real inputs to the interpolation. Each output is an internally computable rational Cauchy name with controlled errors. Input and output use actual model functions. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {a b f x : Fn M} {z r y U V : Real M} {i j k m n w : N M}

open RR.Internal.Rounding FirstJump.Minima.Internal
variable {c d : Real M} {g : Fn M} {p q t : N M}

/-- A strict gap between binary scalars, witnessed by a pair of disjoint
prefix intervals with positive separation. -/
def Domain (r c : Real M) := ∃ m, Below r (cp (S (rank c m)) (pow m))
def query (c : Real M) (n : N M) := cp (rank c n) (pow n)
def segmentIndex (x : Fn M) (k : N M) (c : Real M) (n : N M) :=
  minim (Cross x k (query c n))

theorem prefix_bound (c : Real M) (m n : N M) :
    stretch (rank c n) m < stretch (S (rank c m)) n := by
  have e := rankLower c n m
  rw [comm n m] at e
  exact llt e (rank_grow _ (next _) _)

theorem Domain.below (h : Domain r c) (n : N M) : Below r (query c n) := by
  obtain ⟨m,s,e⟩ := h
  rw [lo_cp,hi_cp,times_comm,times_pow] at e
  refine ⟨s,?_⟩
  rw [query,lo_cp,hi_cp,times_comm,times_pow]
  have q := stretch_lt s (prefix_bound c m n)
  rw [stretch_swap _ n s,stretch_swap _ m s] at q
  have v := IU823FO.trans q (stretch_lt n e)
  rw [stretch_swap (rank r s)] at v
  exact (total _ _).resolve_left fun g => nlt (stretch_mono m g) v

theorem chosen (u : Computes f a) (v : Computes f b) (h : Name r b)
    (l : ∀ n, clock a b k n ≤ rank r (plus n k)) (g : Domain r c) (m : N M) :
    Machine.Smallest (Cross (clock a b k) k (query c m))
      (segmentIndex (clock a b k) k c m) :=
  min_spec (testRow (T:=Cross (clock a b k) k) (checkCross (clockPC u v (kon k) ident) k) _)
    ((cross_iff u.1 v.1 h l _).mpr (g.below m))

theorem segmentIndex_pc (u : Computes (bit y) a) (v : Computes (bit y) b) (h : Name r b)
    (l : ∀ n, clock a b k n ≤ rank r (plus n k)) (g : Domain r c) :
    Computes (bit (join y c)) (segmentIndex (clock a b k) k c) := by
  have t : Computes (bit (join y c)) (query c) :=
    (Computes.trans (join_r y c) (rank_self c)).pair (shiftPC (kon 1) ident)
  have p := Computes.trans (join_l y c) (checkCross (clockPC u v (kon k) ident) k)
  apply Computes.search (p.ap ((t.ap ident.left).pair ident.right))
  intro i
  simp only [lo_cp,hi_cp,ne_eq,zero_test]
  exact chosen u v h l g i

/-- The nth rational answer is interpolation at the lower endpoint of
the nth input prefix. -/
def trace (x a : Fn M) (k : N M) (c : Real M) (n : N M) :=
  answer x a k (query c n) (segmentIndex x k c n)

theorem trace_pc (u : Computes (bit y) a) (v : Computes (bit y) b) (h : Name r b)
    (l : ∀ n, clock a b k n ≤ rank r (plus n k)) (g : Domain r c) :
    Computes (bit (join y c)) (trace (clock a b k) a k c) := by
  have t : Computes (bit (join y c)) (query c) :=
    (Computes.trans (join_r y c) (rank_self c)).pair (shiftPC (kon 1) ident)
  have p := Computes.trans (join_l y c) (answerPC (clockPC u v (kon k) ident) u k)
  exact (p.ap (t.pair (segmentIndex_pc u v h l g))).cong fun _ => by
    simp only [trace,lo_cp,hi_cp]

theorem trace_below (u : Computes f a) (v : Computes f b)
    (ha : Name z a) (hb : Name r b) (hz : MartinLof y z)
    (l : ∀ n, clock a b k n ≤ rank r (plus n k)) (g : Domain r c) (m : N M) :
    0 < hi (trace (clock a b k) a k c m) ∧ Below z (trace (clock a b k) a k c m) :=
  answer_below u.1 v.1 ha hz (chosen u v hb l g m)

end FirstJump.Transfer.Internal
