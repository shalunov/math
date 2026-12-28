import IU13BStreamClosed

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

open Projective IU16410.ZFCModel.Bank13B2
variable (e : Inclusion M E) {U : E.obj}

/-- A tape in the later model with an eventually constant tail
comes from the earlier one, including at a nonstandard cutoff. -/
theorem old (hx : real E U) (u : Eventually E E.omega U) :
    ∃ x, real M x ∧ Eventually M M.omega x ∧ e.j x = U := by
  obtain ⟨k,hk,h⟩ := (fixed_tapes E U).mp u
  rw [←e.natural] at hk
  obtain ⟨n,hn,rfl⟩ := (e.members _ _).mp hk
  obtain ⟨Y,y⟩ := E.cut (e.j (M.succ n)) (E.env U) (fun s => E.mem (s 0) (s 1)) (by int16410)
  change ∀ i, E.mem i Y ↔ E.mem i (e.j (M.succ n)) ∧ E.mem i U at y
  obtain ⟨a,_,rfl⟩ := binary_preimage e (M.laws.infinity.1.2 _ hn) (fun _ m => ((y _).mp m).1)
  have t : M.mem n a ↔ E.mem (e.j n) U :=
    (e.mem n a).symm.trans ((y _).trans (and_iff_right
      ((e.mem _ _).mpr ((M.mem_succ _ _).mpr (.inr rfl)))))
  obtain ⟨x,b⟩ := M.cut M.omega (push n (M.env a))
    (fun s => (M.mem (s 0) (s 1) ∧ M.mem (s 0) (s 2)) ∨
      (¬M.mem (s 0) (s 1) ∧ M.mem (s 1) (s 2))) (by int16410)
  change ∀ i, M.mem i x ↔ M.mem i M.omega ∧ ((M.mem i n ∧ M.mem i a) ∨
    (¬M.mem i n ∧ M.mem n a)) at b
  have out (i) (hi : M.mem i M.omega) (l : ¬M.mem i n) : M.mem i x ↔ M.mem n a := by
    simp only [b i,hi,l,false_and,not_false_eq_true,true_and,false_or]
  have align (i) (hi : M.mem i M.omega) : M.mem i x ↔ E.mem (e.j i) U := by
    by_cases p : M.mem i n
    · rw [b,and_iff_right hi,and_iff_right p,or_iff_left (fun g => g.1 p)]
      exact (e.mem _ _).symm.trans ((y _).trans (and_iff_right
        ((e.mem _ _).mpr ((M.mem_succ _ _).mpr (.inl p)))))
    exact (out _ hi p).trans (t.trans
      (h (e.j i) (by rw [←e.natural,e.mem]; exact hi) (fun v => p ((e.mem _ _).mp v))).symm)
  refine ⟨x,(M.laws.power_spec _ _).mpr (fun _ q => ((b _).mp q).1),
    (fixed_tapes M _).mpr ⟨n,hn,fun i hi p =>
      (out i hi p).trans (out n hn (not_self M n)).symm⟩,?_⟩
  apply E.laws.ext
  intro z
  constructor
  · intro g
    obtain ⟨i,l,rfl⟩ := (e.members _ _).mp g
    exact (align _ ((b _).mp l).1).mp l
  intro g
  have v := (E.laws.power_spec _ _).mp hx z g
  rw [←e.natural] at v
  obtain ⟨i,l,rfl⟩ := (e.members _ _).mp v
  exact (e.mem _ _).mpr ((align _ l).mpr g)

end IU13B.ModelBT.Wadge.Rank.Successor
