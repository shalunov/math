import WeftClosureFormula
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

theorem elementary_code :
    internalElementary V V.omega X Y j ↔ IU13B1.Large.Elementary V X Y j := by
  unfold internalElementary IU13B1.Large.Elementary
  rw [embeds,and_assoc]
  refine and_congr_right fun f => and_congr_right fun _ => forall_congr' fun n =>
    imp_congr_right fun _ => forall_congr' fun U => forall_congr' fun B => imp_congr_right fun u =>
    imp_congr_right fun b => forall_congr' fun D => forall_congr' fun R =>
    imp_congr (forall_congr' fun H => imp_congr (table_closed u b) Iff.rfl) ?_
  refine forall_congr' fun s => forall_congr' fun t => imp_congr_right fun k => imp_congr_right fun v =>
    imp_congr (forall_congr' fun i => imp_congr_right fun l => ?_) Iff.rfl
  have m := (u _).mp k
  have q := (b _).mp v
  constructor
  · rintro ⟨x,y,h,w,p⟩
    rw [map_at m h,map_at f w,map_at q p]
  intro h
  have z := (m.2 i l).1
  exact ⟨_,_,(m.2 i l).2,(f.2 _ z).2,h ▸ (q.2 _ l).2⟩

def IsNext (V : ZFCModel.{0}) (x y : V.obj) :=
  ∀ z, V.mem z y ↔ V.mem z x ∨ z = x

def CodeLevels (V : ZFCModel.{0}) (a H : V.obj) :=
  ∃ b Y, IsNext V a b ∧ V.Map H b Y ∧
    ∀ i, V.mem i b → ∀ W, V.atPair H i W → ∀ x,
      V.mem x W ↔ ∃ j u, V.mem j i ∧ V.atPair H j u ∧ V.sub x u

theorem levels_form (a H : Nat) : Uniform (fun M s => CodeLevels M (s a) (s H)) := by
  unfold CodeLevels IsNext
  repeat first | apply graph_mapF | apply SyntaxAll.entryF | apply subF | apply memF | apply eqF |
    apply SyntaxAll.cond | apply con | apply dis | apply toF | apply allF | apply exF

theorem levels_code (o : V.Ordinal a) : CodeLevels V a H ↔ levels V a H := by
  have sub (i j) (h : V.mem i (V.succ a)) (p : V.mem j i) : V.mem j (V.succ a) := by
    rcases (V.mem_succ _ _).mp h with g|rfl
    · exact (V.mem_succ _ _).mpr (.inl (o.1 _ g _ p))
    exact (V.mem_succ _ _).mpr (.inl p)
  constructor
  · rintro ⟨b,Y,q,m,w⟩
    have h : b = V.succ a := V.laws.ext _ _ fun z => (q z).trans (V.mem_succ _ _).symm
    subst b
    refine ⟨⟨_,m⟩,fun i y x => (w _ y _ (m.2 _ y).2 _).trans ?_⟩
    exact ⟨fun ⟨j,_,t,r,l⟩ => ⟨j,t,(map_at m r).symm ▸ l⟩,
      fun ⟨j,t,l⟩ => ⟨_,_,t,(m.2 _ (sub _ _ y t)).2,l⟩⟩
  rintro ⟨⟨Y,m⟩,k⟩
  refine ⟨V.succ a,Y,fun _ => V.mem_succ _ _,m,?_⟩
  intro i y W r x
  rw [←map_at m r,k i y]
  exact ⟨fun ⟨j,t,l⟩ => ⟨_,_,t,(m.2 _ (sub _ _ y t)).2,l⟩,
    fun ⟨j,_,t,w,l⟩ => ⟨j,t,(map_at m w).symm ▸ l⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
