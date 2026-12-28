import WeftHeights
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

def drawn (V : ZFCModel.{0}) (S : V.obj) (φ : V.obj → Prop) :=
  ∃ B, V.mem B S ∧ ∀ x, V.mem x (C V) → (V.mem x B ↔ φ x)

theorem drawn_congr {φ ψ : V.obj → Prop} (w : drawn V S φ)
    (e : ∀ x, V.mem x (C V) → (φ x ↔ ψ x)) : drawn V S ψ := by
  obtain ⟨B,b,c⟩ := w
  exact ⟨B,b,fun i u => (c i u).trans (e i u)⟩

theorem drawn_nor (n : nodeBank V N) (s : classes V N S) (h : V.sub Y S) (c : Count V Y)
    (w : V.mem u (C V)) :
    drawn V S (fun x => ¬ fires V u x ∧ ¬ ∃ D, V.mem D Y ∧ V.mem x D) := by
  obtain ⟨A,a,b⟩ := gather_nodes s h c
  obtain ⟨T,l⟩ := V.cut A (V.env Y)
    (fun r => ∃ i B, r 0 = V.ordered i B ∧ V.mem B (r 1)) (by int16410)
  have eq (x) : sourceHit V T x ↔ ∃ D, V.mem D Y ∧ V.mem x D := by
    constructor
    · rintro ⟨i,D,p,j⟩
      obtain ⟨_,_,_,e,v⟩ := (l _).mp p
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      exact ⟨D,v,j⟩
    rintro ⟨D,v,j⟩
    obtain ⟨i,z⟩ := b _ v
    exact ⟨i,D,(l _).mpr ⟨z,_,_,rfl,v⟩,j⟩
  obtain ⟨B,m⟩ := V.cut (C V) (push u (V.env T))
    (fun r => ¬fires V (r 1) (r 0) ∧ ¬sourceHit V (r 2) (r 0))
    (by unfold fires sourceHit; int16410)
  have p : equation V (C V) T u B := fun _ i => (m _).trans (and_iff_right i)
  exact ⟨B,add_root n s a (fun _ i => ((m _).mp i).1) (fun _ i => ((l _).mp i).1) w p,
    fun _ i => (p _ i).trans (and_congr Iff.rfl (not_congr (eq _)))⟩

end IU13B2.Dyadic.InternalTree.Loom
