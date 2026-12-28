import TreeSimultaneous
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

open Fragment FirstTrace IU11121.Forcing IU11121.Extension
variable {forms : List Formula}

def SelectReal (V : ZFCModel.{0}) (E o j N a b : V.obj) :=
  ∀ i, V.mem i b ↔ V.mem i o ∧ ∃ x, V.atPair j i x ∧ Seek V E a x N

structure BitOps (V : ZFCModel.{0}) (A j : V.obj) : Prop where
  dense : ∀ N, V.mem N A → ∃ B, V.mem B A ∧
    ∀ a, V.mem a B ↔ V.mem a (pres V).carrier ∧ Every V (pres V).edges j N a
  bits : ∀ N a, V.mem N A → V.mem a A →
    ∃ b, V.mem b A ∧ SelectReal V (pres V).edges V.omega j N a b

theorem bit_ops (h : Universe V k χ H) (p : V.mem (pres V).carrier H)
    (o : V.mem V.omega H) (j : V.obj) : Enough V H (fun A => BitOps V A j) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  let E := (pres V).edges
  let P := (pres V).carrier
  obtain ⟨_,r⟩ := V.relate T H (push P (push E (V.env j)))
    (fun s => ∃ N, s 0 = V.ordered N N ∧ ∀ a, V.mem a (s 1) ↔
      V.mem a (s 2) ∧ Every V (s 3) (s 4) N a) (by
        repeat first | apply dEvery | apply D.atom | apply D.both | apply D.some
                     | apply D.every | apply D.orderedEq | apply D.iff)
  obtain ⟨_,u⟩ := V.relate T H (push E (push V.omega (V.env j)))
    (fun s => ∃ N a, s 0 = V.ordered N a ∧ SelectReal V (s 2) (s 3) (s 4) N a (s 1)) (by
      unfold SelectReal
      repeat first | apply dSeek | apply D.orderedEq | apply D.some | apply D.both
                   | apply D.atPair | apply D.every | apply D.iff | apply D.atom)
  apply ((collect t r).both (collect t u)).apply
  rintro A _ ⟨g,l⟩
  constructor
  · intro N m
    obtain ⟨_,v⟩ := V.cut P (push E (push j (V.env N)))
      (fun s => Every V (s 1) (s 2) (s 3) (s 0)) (dEvery V 1 2 3 0)
    obtain ⟨_,b,_,w,k⟩ := g _ _ m m
      ⟨_,h.subset p (fun _ x => ((v _).mp x).1),N,rfl,v⟩
    obtain rfl := (ordered_inj (M := V) w).1
    exact ⟨_,b,k⟩
  intro N a n m
  obtain ⟨_,v⟩ := V.cut V.omega (push E (push j (push N (V.env a))))
    (fun s => ∃ x, V.atPair (s 2) (s 0) x ∧ Seek V (s 1) (s 4) x (s 3))
    (by apply D.some; apply D.both; apply D.atPair; apply dSeek)
  obtain ⟨_,b,_,_,w,k⟩ := l _ _ n m
    ⟨_,h.subset o (fun _ x => ((v _).mp x).1),N,a,rfl,v⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) w
  exact ⟨_,b,k⟩

end IU13B2.Dyadic.InternalTree
