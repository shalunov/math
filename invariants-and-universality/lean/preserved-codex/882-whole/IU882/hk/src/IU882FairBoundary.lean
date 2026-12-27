import IU882FairTests
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Fair
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {p q f : Fn M} {x y z : Real M} {r t : Γ → Real M}


theorem sides (h : ¬ Undecided M) (G : M.obj) : full M G ∨ full M (diff M (Q M) G) := by
  obtain ⟨B,e⟩ := sep (Q M) ((V.root M).mem (V.const G))
  have t : M.sub B (Q M) := fun _ l => ((e _).mp l).1
  by_cases a : full M B
  · exact .inl (mono (P:=fun x => M.mem x B) a fun _ _ k => ((e _).mp k).2)
  have b : full M (diff M (Q M) B) := byContradiction fun k => h ⟨_,t,a,k⟩
  right
  exact mono (P:=fun x => M.mem x (diff M (Q M) B)) b fun x v u =>
    (diff_spec _ _ _).mpr ⟨v,fun j => ((diff_spec _ _ _).mp u).2 ((e x).mpr ⟨v,j⟩)⟩

theorem full_law (d : ¬ Undecided M) (k : ¬ Conflict M) : ∃ R, RandomQ M R := by
  apply makeUltra _ _ (dFull M) (trivial_full _) _ _ (sides d)
  · exact fun e => k (triple_conflict e e e (fun _ _ t => (M.empty_spec _ t).elim))
  · intro A B T a b l
    rcases sides d T with c|c
    · exact c
    exact (k (triple_conflict a b c (fun x _ u v w =>
      ((diff_spec _ _ _).mp w).2 (l x u v)))).elim

variable {R : M.obj}
theorem big_full (r : RandomQ M R) {P : M.obj → Prop} (d : D (base M) P) :
    Big M R P ↔ typical M P := by
  obtain ⟨A,t⟩ := sep (Q M) d
  have a : M.sub A (Q M) := fun _ l => ((t _).mp l).1
  rw [big_congr (q:=fun x => M.mem x A) r.1 (fun x l => by rw [t,and_iff_right l]),
    r.1.big_iff a,r.2 A a]
  exact ⟨fun v => mono (P:=fun x => M.mem x A) v fun _ _ h => ((t _).mp h).2,
    fun v => mono (R:=fun x => M.mem x A) v fun _ l h => (t _).mpr ⟨l,h⟩⟩

def Formula2 (M : Model.{u}) (P : M.obj → M.obj → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → M.obj}, V A x → V A y →
      D A (fun i => P (x i) (y i))

theorem test_pair (r : RandomQ M R) (P : M.obj → M.obj → Prop) (d : Formula2 M P)
    (a : Big M R fun x => Big M R (P x)) : rows M P :=
  mono ((big_full r (dBig R (d (V.root M).up (V.last _)))).mp a)
    (fun _ _ h => (big_full r (d (V.const _) (V.root M))).mp h)

theorem reverse (r : RandomQ M R) (k : ¬ Conflict M) (P : M.obj → M.obj → Prop)
    (d : Formula2 M P) (a : Big M R fun x => Big M R (P x)) :
    Big M R fun y => Big M R fun x => P x y := by
  rcases r.1.decide (dBig (p:=fun y x => P x y) R (d (V.last _) (V.root M).up)) with b|b
  · exact b
  apply False.elim
  apply k
  apply conflict (P:=P) (d (vFirst (V.root M)) (vSecond (V.root M))) (test_pair r P d a)
  apply test_pair r _ (fun y x => (d x y).neg)
  exact r.1.mono b fun y _ h =>
    (r.1.decide (d (V.root M) (V.const y))).resolve_left h

theorem fair_from_tests (d : ¬ Undecided M) (k : ¬ Conflict M) : RandomFubini M := by
  obtain ⟨R,r⟩ := full_law d k
  exact ⟨R,r,fun H =>
    ⟨reverse r k (M.atPair H) (fun x y => (x.ord y).mem (V.const H)),
     reverse r k (fun y x => M.atPair H x y) (fun y x => (x.ord y).mem (V.const H))⟩⟩

/-- Isolate just the two unproved measure tests, with no supplied
laws or existence assumptions. This does not assert Common itself. -/
theorem boundary (ad : AD M) : Common M ∨ Undecided M ∨ Conflict M := by
  by_cases d : Undecided M
  · exact .inr (.inl d)
  by_cases k : Conflict M
  · exact .inr (.inr k)
  obtain ⟨R,r,c⟩ := fair_from_tests d k
  obtain ⟨L,_,_,_,_,l,_,_,_,_,_,_,h⟩ := uniform_extension ad
  obtain ⟨_,U,_,_,u,_,_,a,b,_,g⟩ := h R r.1
  refine .inl ⟨U,u,⟨L,l,a⟩,b,fun I t _ _ => ?_⟩
  obtain ⟨W,w,j,z⟩ := random_image r I t
  exact ⟨W,j,g _ _ w (c.image r.1 w z) z⟩
end IU882.Fair
