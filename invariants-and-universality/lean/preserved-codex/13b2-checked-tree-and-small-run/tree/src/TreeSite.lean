import TreeCanonical
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension SyntaxAll
namespace Construction
variable {φ₀ ψ₀ : Formula} {Ω o h M T' D' A' : V.obj}

def Row (V : ZFCModel.{0}) (T a p v : V.obj) := V.atPair T p (V.ordered a v)

def Same (V : ZFCModel.{0}) (a T T' : V.obj) :=
  ∀ p v, Row V T a p v ↔ Row V T' a p v

def Follows (V : ZFCModel.{0}) (T x v p : V.obj) :=
  ∃ r, Bank13B2.Prefix V p x r ∧ Row V T x r v

def On (V : ZFCModel.{0}) (Ω o a T p : V.obj) :=
  (∀ t, V.mem t p → ∃ x v, t = V.ordered x v) ∧
  (∀ x v w, V.atPair p x v → V.atPair p x w → v = w) ∧
  (∃ A, V.sub A Ω ∧ V.AtMost A o ∧ ∀ x, support V p x → V.mem x A) ∧
  early V p a ∧ ∀ x v, V.atPair p x v → Follows V T x v p

def Site (V : ZFCModel.{0}) (Ω o a T D P E : V.obj) :=
  (∀ p, V.mem p P ↔ On V Ω o a T p) ∧ V.Rel P P E (below V D)

theorem dRow (V : ZFCModel.{0}) (T a p v : Nat) :
    V.D (fun s => Row V (s T) (s a) (s p) (s v)) := by
  have h : V.D (fun s => ∃ t, t = V.ordered (s a) (s v) ∧ V.atPair (s T) (s p) t) := by int16410
  exact h.congr fun _ => ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

theorem dOn (V : ZFCModel.{0}) (Ω o a T p : Nat) :
    V.D (fun s => On V (s Ω) (s o) (s a) (s T) (s p)) := by
  unfold On early support Follows Bank13B2.Prefix
  repeat first | apply dRow | apply ZFCModel.D.atMost | apply ZFCModel.D.atom | apply ZFCModel.D.orderedEq | apply ZFCModel.D.atPair
               | apply ZFCModel.D.both | apply ZFCModel.D.imp | apply ZFCModel.D.iff | apply ZFCModel.D.equal | apply ZFCModel.D.sub
               | apply ZFCModel.D.some | apply ZFCModel.D.every

theorem dBelow (V : ZFCModel.{0}) (D p q : Nat) :
    V.D (fun s => below V (s D) (s p) (s q)) := by
  have h : V.D (fun s => ∀ x w, V.atPair (s q) x w → ∃ v, V.atPair (s p) x v ∧
      (v = w ∨ ∃ r i, Bank13B2.Prefix V (s p) x r ∧ i = V.ordered v w ∧ Row V (s D) x r i)) := by
    unfold Bank13B2.Prefix
    repeat first | apply dRow | apply ZFCModel.D.atom | apply ZFCModel.D.orderedEq | apply ZFCModel.D.atPair | apply ZFCModel.D.both
                 | apply ZFCModel.D.imp | apply ZFCModel.D.iff | apply ZFCModel.D.equal | apply ZFCModel.D.either | apply ZFCModel.D.some | apply ZFCModel.D.every
  apply h.congr
  intro s
  exact forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => or_congr Iff.rfl
      ⟨fun ⟨_,_,g,rfl,i⟩ => ⟨_,g,i⟩,fun ⟨_,g,i⟩ => ⟨_,_,g,rfl,i⟩⟩

theorem dSite (V : ZFCModel.{0}) (Ω o a T D P E : Nat) :
    V.D (fun s => Site V (s Ω) (s o) (s a) (s T) (s D) (s P) (s E)) := by
  unfold Site ZFCModel.Rel
  repeat first | apply dOn | apply dBelow | apply ZFCModel.D.atom | apply ZFCModel.D.orderedEq | apply ZFCModel.D.atPair
               | apply ZFCModel.D.both | apply ZFCModel.D.imp | apply ZFCModel.D.iff | apply ZFCModel.D.some | apply ZFCModel.D.every

theorem site (V : ZFCModel.{0}) (Ω o a T D : V.obj) : ∃ P E, Site V Ω o a T D P E := by
  obtain ⟨P,m⟩ := V.cut (V.power (Cross.children V T)) (push Ω (push o (push a (V.env T))))
    _ (dOn V 1 2 3 4 0)
  change ∀ p, V.mem p P ↔ V.mem p (V.power (Cross.children V T)) ∧ On V Ω o a T p at m
  obtain ⟨E,e⟩ := V.relate P P (V.env D) (fun s => below V (s 2) (s 0) (s 1)) (dBelow V 5 0 1)
  refine ⟨P,E,?_,e⟩
  intro p
  refine (m p).trans ⟨And.right,fun h => ⟨(V.laws.power_spec _ _).mpr ?_,h⟩⟩
  intro x n
  obtain ⟨i,v,rfl⟩ := h.1 _ n
  obtain ⟨r,_,b⟩ := h.2.2.2.2 _ _ n
  exact second_bound b
end Construction

end IU13B2.Dyadic.InternalTree
