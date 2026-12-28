import WeftWoodin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open IU13B1.Large
variable {δ α κ η ρ : V.obj}
open SyntaxAll

theorem codes_form (n X U : Nat) : Uniform (fun M s => IU13B1.Large.codes M (s n) (s X) (s U)) := by
  unfold IU13B1.Large.codes
  apply allF
  apply SyntaxAll.cond
  · apply memF
  apply graph_mapF

theorem column_form (n X f g i : Nat) :
    Uniform (fun M s => column M (s n) (s X) (s f) (s g) (s i)) := by
  apply SyntaxAll.change (P₀ := fun M s => M.Map (s f) (s n) (s X) ∧ M.Map (s g) (s n) (s X) ∧
    ∀ h, M.mem h (s n) → ¬ h = s i → ∃ y, M.atPair (s f) h y ∧ M.atPair (s g) h y)
  · apply con
    · apply graph_mapF
    apply con
    · apply graph_mapF
    packetFO
  intro M s
  refine and_congr_right fun a => and_congr_right fun b => forall_congr' fun x =>
    imp_congr_right fun h => imp_congr_right fun _ => ?_
  exact ⟨fun ⟨_,v,w⟩ => (map_at a v).trans (map_at b w).symm,
    fun q => ⟨_,(a.2 _ h).2,q.symm ▸ (b.2 _ h).2⟩⟩

theorem project_form (n X D i Y : Nat) :
    Uniform (fun M s => IU13B1.Large.project M (s n) (s X) (s D) (s i) (s Y)) := by
  unfold IU13B1.Large.project
  repeat first | apply column_form | apply memF | apply SyntaxAll.cond | apply con | apply allF | apply exF

def internalAtom (V : ZFCModel.{0}) (U D i j : V.obj) (q : Prop) :=
  ∀ s, V.mem s D ↔ V.mem s U ∧ ∃ x y, V.atPair s i x ∧ V.atPair s j y ∧
    ((q ∧ x = y) ∨ (¬ q ∧ V.mem x y))

theorem atom_code (c : IU13B1.Large.codes V n X U) (a : V.mem i n) (b : V.mem j n) (q : Prop) :
    internalAtom V U D i j q ↔ atom V U D i j q := by
  refine forall_congr' fun s => iff_congr Iff.rfl (and_congr_right fun z => ?_)
  have h := (c _).mp z
  constructor
  · rintro ⟨x,y,l,k,u⟩
    rw [map_at h l,map_at h k]
    exact u
  exact fun u => ⟨_,_,(h.2 _ a).2,(h.2 _ b).2,u⟩

theorem internal_atom_form (U D i j : Nat) (q : Prop) :
    Uniform (fun M s => internalAtom M (s U) (s D) (s i) (s j) q) := by
  by_cases h : q
  · simp only [internalAtom,h,true_and,not_true_eq_false,false_and,or_false]
    packetFO
  simp only [internalAtom,h,false_and,not_false_eq_true,true_and,false_or]
  packetFO

end IU13B2.Dyadic.InternalTree.Loom
