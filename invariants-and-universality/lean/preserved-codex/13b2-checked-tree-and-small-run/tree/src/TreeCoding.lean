import TreeBank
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

/-- Each node and edge is a literal old ordered code. A single natural
identifies the whole tagged node, including both finite padded vectors. -/
structure Numbering (V : ZFCModel.{0}) (T E j Z C₀ : V.obj) : Prop where
  codes : V.Map j T V.omega
  unique : V.InjOn j T
  range : ∀ n, V.mem n Z ↔ ∃ x, V.mem x T ∧ V.atPair j x n
  edges : V.Rel Z Z C₀ (fun n m => ∃ x y, V.atPair j x n ∧ V.atPair j y m ∧ V.atPair E x y)

theorem number (e : V.obj) (h : Count V T) : ∃ j Z c, Numbering V T e j Z c := by
  obtain ⟨j,v,w⟩ := h
  obtain ⟨Z,b⟩ := V.cut V.omega (push T (V.env j))
    (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0)) (by int16410)
  obtain ⟨c,g⟩ := V.relate Z Z (push j (V.env e))
    (fun s => ∃ x y, V.atPair (s 2) x (s 0) ∧ V.atPair (s 2) y (s 1) ∧ V.atPair (s 3) x y)
    (by int16410)
  refine ⟨_,_,_,v,w,?_,g⟩
  intro n
  rw [b]
  exact ⟨And.right,fun p => ⟨by obtain ⟨_,_,h⟩ := p; exact (pair_domain v h).2,p⟩⟩

theorem numbered (h : Search V S a f B₀ T E) (w : StemCode.ValidStems W S) :
    ∃ j Z c, Numbering V T E j Z c := by
  obtain ⟨M,b,k⟩ := container (a := a) (f := f) (B₀ := B₀) (stems_count w)
  exact number E (ZFCModel.trans (sub_bound (fun _ n => k _ ((h.nodes _).mp n))) b)

theorem frame_mem (h : Search V S a f B₀ T E) :
    V.mem (Box V s m n w u v) T ↔ Frame V V.omega (C V) S a f B₀ s m n w u v := by
  rw [h.nodes]
  constructor
  · rintro ⟨_,_,_,_,_,_,e,l⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := box_eq e
    exact l
  exact fun d => ⟨_,_,_,_,_,_,rfl,d⟩

end IU13B2.Dyadic.InternalTree
