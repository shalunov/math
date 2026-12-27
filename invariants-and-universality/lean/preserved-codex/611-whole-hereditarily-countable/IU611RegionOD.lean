import IU611Region

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

theorem splitOD (o : OD M w w (M.ordered u v)) : OD M w w u ∧ OD M w w v := by
  constructor
  · apply odFrom o (P:=fun p x => ∃ y, p = M.ordered x y)
    · intro α Δ P X hp hx; repeat' pureStep
    exact fun _ => ⟨fun ⟨_,h⟩ => (orderedEq.mp h).1.symm,fun h => by cases h;exact ⟨_,rfl⟩⟩
  apply odFrom o (P:=fun p y => ∃ x, p = M.ordered x y)
  · intro α Δ P X hp hx; repeat' pureStep
  exact fun _ => ⟨fun ⟨_,h⟩ => (orderedEq.mp h).2.symm,fun h => by cases h;exact ⟨_,rfl⟩⟩

theorem relationOD (hc : Cantor M c) (sq : Square M r c)
    (code : ReadsGraph M c r u d t l f n) (ou : OD M w w u) : OD M w w r := by
  have e := (code.defines hc sq).1
  apply odFromTwo ou (cantorOD w hc) (P:=DescribesRelation M)
  · intro α Δ X Y Z hx hy hz;apply L.Pure.describesRelation <;> assumption
  exact fun _ => ⟨fun h => z.ext _ _ (fun i => (h i).trans (e i).symm),fun l => l.symm ▸ e⟩

theorem meetOD (oa : OD M u u a) (ob : OD M u u b) :
    ∃ d, OD M u u d ∧ ∀ x, M.mem x d ↔ M.mem x a ∧ M.mem x b := by
  obtain ⟨d,h⟩ := separate a (P:=fun x => M.mem x b) (by repeat' foStep)
  refine ⟨d,?_,h⟩
  apply odFromTwo oa ob (P:=fun a b d => ∀ x, M.mem x d ↔ M.mem x a ∧ M.mem x b)
  · intro α Δ X Y Z hx hy hz;repeat' pureStep
  exact fun _ => ⟨fun e => z.ext _ _ (fun i => (e i).trans (h i).symm),fun l => l.symm ▸ h⟩

end IU611.Fusion
