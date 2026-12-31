import MartinLR.MarkBridge
import MartinLR.Statement

/-! Concrete hyperarithmetic reduction, using one fixed countable order.
The branch exclusions are separate mathematical tasks. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal AboveJump cone_cofinal)
open FirstJump.Minima.Internal (LexLE RandomMinimum EffectivelyClosed uniform_of_le vanLambalgen)
noncomputable section
namespace MartinLR
open Classical Computes Hyp
universe u
variable {M : Model.{u}} {x a m o K B : Real M} {P : Real M → Prop} {F : Real M → M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

theorem first_suffix (k : Full K) (p : Upper K x B) (r : RandomMinimum x a) :
    ∃ y, Marks.Minimum (bits K) (fun z => ¬OpenAt (Joint.test (join x a)) 0 z) y ∧
      MartinLof (join x a) y ∧
      Marks.RandomMark x (sumOrd (natural M) (bits K)) (join a y) ∧
      degree (join x (join a y)) = degree (hierarchy (onePlus K) x) ∧
      TLe B (join x (join a y)) ∧ TLe (jump (jump B)) (join x (join a y)) := by
  obtain ⟨s,P,d,m⟩ := ordinary_mark.mpr r
  obtain ⟨y,h,b,l⟩ := relative_tail k d m s
  exact ⟨y,b,l,h,(Wang.first_read k p.1 h).2.1,Wang.all_first k p h⟩

theorem ordered_suffix (k : Full K) (p : Upper K x B)
    (h : Full o) (u : TLe o x) (r : Marks.RandomMark x (bits o) a) :
    ∃ y, Marks.Minimum (bits K) (fun z => ¬OpenAt (Joint.test (join x a)) 0 z) y ∧
      MartinLof (join x a) y ∧
      Marks.RandomMark x (sumOrd (bits o) (bits K)) (join a y) ∧
      degree (join x (join a y)) = degree (hierarchy (sumOrd o K) x) ∧
      TLe B (join x (join a y)) ∧ TLe (jump (jump B)) (join x (join a y)) := by
  obtain ⟨s,P,d,m⟩ := r
  obtain ⟨y,t,b,l⟩ := relative_tail k d m s
  exact ⟨y,b,l,t,(Wang.sum_read h k u p.1 t).2.1,Wang.all_appended k p h u t⟩

theorem fixed_hyp (ad : AD M) (f : DegreeMap F) (b : Cofinal (BoundedAt HYP F)) :
    ∃ K : Real M, Full K ∧ OnCone (BoundedAt (Upper K) F) :=
  Hyp.fixed_lr ad f b

theorem hyp_reduction (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (g : OnCone (Raises F)) (b : Cofinal (BoundedAt HYP F)) (n : ¬OnCone (AboveJump F)) :
    ∃ K : Real M, Full K ∧ OnCone (BoundedAt (Upper K) F) ∧
      OnCone (fun x => ¬AboveJump F x) ∧
      (Cofinal (FixedCapture (Upper K) F) ∨
        OnCone (Preserves F) ∧ Cofinal (StreamAt (Upper K) F)) := by
  obtain ⟨K,k,h⟩ := fixed_hyp ad f b
  exact ⟨K,k,h,fixed_reduction ad dc f g (cone_cofinal h) n⟩

theorem hyp_statement (M : Model.{u}) :
    Statement (M:=M) HYP ↔ GraphStatement (M:=M) HYP :=
  graph_exact

end MartinLR
