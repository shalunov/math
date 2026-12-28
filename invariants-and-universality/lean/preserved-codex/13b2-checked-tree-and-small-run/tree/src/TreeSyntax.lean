import TreeStencil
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

theorem dSame (V : ZFCModel.{0}) (m w u v : Nat) :
    V.D (fun e => Same V (e m) (e w) (e u) (e v)) := by
  unfold Same MatchesWord
  int16410

theorem dShort (V : ZFCModel.{0}) (t n : Nat) :
    V.D (fun e => Short V (e t) (e n)) := by
  unfold Short
  repeat first | apply dRow | apply D.sub | apply D.imp | apply D.both | apply D.every

theorem dReject (V : ZFCModel.{0}) (o c a B₀ s m n u v : Nat) :
    V.D (fun e => Reject V (e o) (e c) (e a) (e B₀) (e s) (e m) (e n) (e u) (e v)) := by
  unfold Reject
  repeat first | apply dCompare | apply dTests | apply dShort | apply D.orderedEq
               | apply D.atPair | apply D.atom | apply D.neg | apply D.imp
               | apply D.both | apply D.sub | apply D.every | apply D.some

theorem dFrame (V : ZFCModel.{0}) (o c S a f B₀ s m n w u v : Nat) :
    V.D (fun e => Frame V (e o) (e c) (e S) (e a) (e f) (e B₀) (e s) (e m)
      (e n) (e w) (e u) (e v)) := by
  refine D.congr (P := fun e =>
    V.mem (e s) (e S) ∧ V.mem (e m) (e o) ∧ V.mem (e n) (e o) ∧ V.mem (e w) (e o) ∧
    V.sub (e n) (e w) ∧ V.Map (e u) (e m) (e c) ∧ V.Map (e v) (e m) (e c) ∧
    Pad V (e w) (e u) ∧ Pad V (e w) (e v) ∧ Distinct V (e m) (e u) ∧
    Consistent V (e a) (e f) (e m) (e n) (e w) (e u) (e v) ∧
    Reject V (e o) (e c) (e a) (e B₀) (e s) (e m) (e n) (e u) (e v)) ?_ ?_
  · unfold Pad Distinct Consistent MatchesWord
    repeat first | apply dReject | apply D.atPair | apply D.graph | apply D.sub
                 | apply D.atom | apply D.both | apply D.imp | apply D.equal
                 | apply D.iff | apply D.every
  intro e
  constructor
  · rintro ⟨i,j,k,l,m,n,o,p,q,r,s,t⟩
    exact ⟨i,j,k,l,m,n,o,p,q,r,s,t⟩
  rintro ⟨i,j,k,l,m,n,o,p,q,r,s,t⟩
  exact ⟨i,j,k,l,m,n,o,p,q,r,s,t⟩

theorem dNode (V : ZFCModel.{0}) (o c S a f B₀ z : Nat) :
    V.D (fun e => Node V (e o) (e c) (e S) (e a) (e f) (e B₀) (e z)) := by
  unfold Node
  repeat first | apply dBox | apply dFrame | apply D.some | apply D.both

theorem dStep (V : ZFCModel.{0}) (x y : Nat) :
    V.D (fun e => Step V (e x) (e y)) := by
  unfold Step
  repeat first | apply dBox | apply D.succEq | apply dSame | apply D.sub
               | apply D.some | apply D.both

end IU13B2.Dyadic.InternalTree
