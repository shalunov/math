import WeftForest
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

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}

theorem larger_makes (m : makes V (C V) A α B) (s : V.sub A X) : makes V (C V) X α B := by
  obtain ⟨Y,u,y,h⟩ := m
  exact ⟨Y,u,fun _ t => s _ (y _ t),h⟩

theorem union_small (m : V.Map f Y (V.power N)) (p : Count V Y)
    (h : ∀ i, V.mem i Y → Count V (V.app f i)) :
    ∃ A, Count V A ∧ ∀ x, V.mem x A ↔ ∃ i, V.mem i Y ∧ V.mem x (V.app f i) := by
  obtain ⟨A,b⟩ := V.cut N (push Y (V.env f))
    (fun s => ∃ i t, V.mem i (s 1) ∧ V.atPair (s 2) i t ∧ V.mem (s 0) t) (by int16410)
  have u (x) : V.mem x A ↔ ∃ i, V.mem i Y ∧ V.mem x (V.app f i) := by
    constructor
    · intro l
      obtain ⟨_,i,t,c,d,v⟩ := (b _).mp l
      exact ⟨i,c,(map_at m d).symm ▸ v⟩
    rintro ⟨i,c,v⟩
    exact (b _).mpr ⟨(V.laws.power_spec _ _).mp (m.2 _ c).1 _ v,i,_,c,(m.2 _ c).2,v⟩
  obtain ⟨R,r⟩ := V.relate Y A (V.env f)
    (fun s => ∃ t, V.atPair (s 2) (s 0) t ∧ V.mem (s 1) t) (by int16410)
  refine ⟨A,cover_bound (r := R) (omegaInf V) p ?_ ?_,u⟩
  · intro x b₀
    obtain ⟨i,c,v⟩ := (u _).mp b₀
    exact ⟨i,c,(r.2 _ _ c b₀).mpr ⟨_,(m.2 _ c).2,v⟩⟩
  intro i c Z d
  refine trans (sub_bound ?_) (h _ c)
  intro z t
  obtain ⟨v,w⟩ := (d _).mp t
  obtain ⟨_,l,j⟩ := (r.2 _ _ c v).mp w
  exact (map_at m l).symm ▸ j

end IU13B2.Dyadic.InternalTree.Loom
