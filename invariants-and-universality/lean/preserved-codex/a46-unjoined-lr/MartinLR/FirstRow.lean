import MartinLR.Catalog
import MartinLR.Grid.Scheduler
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Replay
open Classical Computes Hyp
open MartinLR.Grid.Schedule.Replay (Catalogue)
open MartinLR.Grid.Schedule.Replay
open FirstJump.Minima.Internal (RandomMinimum)
universe u
variable {M : Model.{u}} {w x y z r s t m P K : Real M} {i j k l d n e g : N M}
variable {Γ : Type u} {A : Ctx M Γ} {X Y Z : Γ → Real M} {I J : Γ → N M}
variable {F : Real M → M.obj} {f h : Fn M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
def first (m : Real M) := Wang.image (fun i => cp 0 i) m
def rest (m : Real M) := Wang.image (fun i => cp (S (lo i)) (hi i)) m

theorem first_bit (m : Real M) (i : N M) : bit (first m) i = bit m (cp 0 i) :=
  Wang.image_bit (show Inside (fun j => cp 0 j) from
    graph_exists ((Num.const 0).cp (Num.norm (V.root M)))) m i

theorem rest_bit (m : Real M) (i j : N M) : bit (rest m) (cp i j) = bit m (cp (S i) j) := by
  let w := Num.norm (V.root M)
  have a : Inside (fun i : N M => cp (S (lo i)) (hi i)) := graph_exists (w.lo.s.cp w.hi)
  rw [rest,Wang.image_bit a,lo_cp,hi_cp]

theorem theta (a : Full K) (j : N M) : Lt (onePlus K) j (S 0) ↔ j = 0 := by
  have l := first_full a
  rcases casesN j with e|⟨i,h⟩
  · subst j
    exact iff_of_true ((l.1.1.2.2.2 _ _ (l.2.1 0) (l.2.1 (S 0)) (Ne.symm (sn _))).resolve_right
      (l.2.2 _)) rfl
  subst j
  rw [suffix_order]
  exact iff_of_false (a.2.2 _) (sn _)

theorem first_degree (a : Full K) (x m : Real M) :
    degree (join x (first m)) = degree (join x (Hyp.lower (onePlus K) m (S 0))) := by
  apply (degree_eq _ _).mpr
  constructor
  · apply join_le (join_l _ _)
    apply (Computes.ap (join_r x (Hyp.lower (onePlus K) m (S 0))) ((kon 0).pair ident)).cong
    intro i
    rw [first_bit,Wang.lowerBit ((theta a _).mpr (lo_cp _ _)) m]
  apply join_le (join_l _ _)
  apply (ident.left.ifz (Computes.ap (join_r x (first m)) ident.right) (kon 0)).cong
  intro i
  by_cases z : lo i = 0
  · rw [ite_eq_left z,first_bit,Wang.lowerBit ((theta a _).mpr z) m,←z,Wang.lohi]
  rw [ite_eq_right z,Wang.lowerZero (fun h => z ((theta a _).mp h))]

theorem column_zero (a : Full K) (x : Real M) :
    degree (join x (first (columns K x))) = degree (jump x) := by
  have v : first (columns K x) = question K x (columns K x) 0 := by
    apply Real.by_bit
    intro i
    exact (first_bit _ _).trans (correct a.1 x 0 (a.2.1 0) i)
  have h : TLe (Hyp.lower K (columns K x) 0) x :=
    (kon 0).cong (fun _ => (Wang.lowerZero (a.2.2 _) _).symm)
  rw [v,question]
  exact (degree_eq _ _).mpr ⟨join_le (le_jump _) (jump_mono (join_le (TLe.refl _) h)),
    (jump_mono (join_l _ _)).trans (join_r _ _)⟩

theorem jump_row (a : Full K) (h : TLe K x)
    (b : Marks.RandomMark x (bits (onePlus K)) m) :
    degree (join x (first m)) = degree (jump x) := by
  have z := (Wang.mark_hierarchy (first_full a) (onePlus_le h) b).2 (S 0)
  exact (first_degree a _ _).trans (z.trans ((first_degree a _ _).symm.trans
    (column_zero (first_full a) x)))

end MartinLR.Replay
