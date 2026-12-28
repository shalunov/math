import TreeOverlap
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

def Run (V : ZFCModel.{0}) (φ ψ : Formula) (Ω o b a T D : V.obj) :=
  ∀ x, V.mem x a → Cell V φ ψ Ω o b x T D

def Block (V : ZFCModel.{0}) (φ ψ : Formula) (Ω o b a T D : V.obj) :=
  Run V φ ψ Ω o b a T D ∧ Cell V φ ψ Ω o b a T D

theorem dRun (V : ZFCModel.{0}) (φ ψ : Formula) (Ω o b a T d : Nat) :
    V.D (fun s => Run V φ ψ (s Ω) (s o) (s b) (s a) (s T) (s d)) := by
  unfold Run
  repeat first | apply dCell | apply D.every | apply D.imp | apply D.atom

theorem dBlock (V : ZFCModel.{0}) (φ ψ : Formula) (Ω o b a T d : Nat) :
    V.D (fun s => Block V φ ψ (s Ω) (s o) (s b) (s a) (s T) (s d)) :=
  (dRun V φ ψ Ω o b a T d).both (dCell V φ ψ Ω o b a T d)

theorem agree (i : V.Ordinal a) (m : Block V φ₀ ψ₀ Ω o b a T D₀)
    (n : Block V φ₀ ψ₀ Ω o b a T' D') : Common V a T D₀ T' D' := by
  apply cell_agree m.2 n.2
  obtain ⟨X,c⟩ := V.cut a (push T (push D₀ (push T' (V.env D'))))
    (fun s => ¬ Common V (s 0) (s 1) (s 2) (s 3) (s 4)) (by
      unfold Common Same
      repeat first | apply dRow | apply D.both | apply D.iff | apply D.neg | apply D.every)
  change ∀ x, V.mem x X ↔ V.mem x a ∧ ¬ Common V x T D₀ T' D' at c
  intro x h
  by_contra ne
  obtain ⟨y,l,u⟩ := V.laws.foundation X (nonempty_set ((c _).mpr ⟨h,ne⟩))
  obtain ⟨k,e⟩ := (c _).mp l
  apply e (cell_agree (m.1 _ k) (n.1 _ k) ?_)
  intro z s
  exact Classical.byContradiction fun f => u _ s ((c _).mpr ⟨i.1 _ k _ s,f⟩)

theorem restrict_run (i : V.Ordinal a) (m : Run V φ₀ ψ₀ Ω o b a T D₀) (h : V.mem x a) :
    Block V φ₀ ψ₀ Ω o b x T D₀ := ⟨fun _ l => m _ (i.1 _ h _ l),m _ h⟩

def Bound (V : ZFCModel.{0}) (φ ψ : Formula) (Ω o b x y : V.obj) :=
  ∃ T D, y = V.ordered T D ∧ Block V φ ψ Ω o b x T D

theorem dBound (V : ZFCModel.{0}) (φ ψ : Formula) (Ω o b x y : Nat) :
    V.D (fun s => Bound V φ ψ (s Ω) (s o) (s b) (s x) (s y)) := by
  unfold Bound
  repeat first | apply dBlock | apply D.orderedEq | apply D.both | apply D.some

theorem collect (m : ∀ x, V.mem x a → ∃ T D, Block V φ₀ ψ₀ Ω o b x T D) :
    ∃ F, ∀ x, V.mem x a → ∃ T D, V.atPair F T D ∧ Block V φ₀ ψ₀ Ω o b x T D := by
  let f : GroundRelation V := fun s => Bound V φ₀ ψ₀ (s 0) (s 1) (s 2)
  have r : InternallyCodedRelation V f := fun ι x y => dBound V φ₀ ψ₀ (ι 0) (ι 1) (ι 2) x y
  obtain ⟨F,k⟩ := ground_internal_witness_bound (ground_transitive_cover V) r
    (push Ω (push o (V.env b))) a
  refine ⟨F,?_⟩
  intro x h
  obtain ⟨T,D',j⟩ := m _ h
  obtain ⟨_,l,U,S,rfl,d⟩ := k _ h ⟨_,T,D',rfl,j⟩
  exact ⟨_,_,l,d⟩
end Construction

end IU13B2.Dyadic.InternalTree
