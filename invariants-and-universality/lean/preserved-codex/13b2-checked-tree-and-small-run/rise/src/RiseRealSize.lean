import RiseSpace
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

theorem family_reals (m : V.AtMost Q (C V)) (u : ∀ p, V.mem p P → Count V p ∧ V.sub p Q) :
    V.AtMost P (C V) := by
  obtain ⟨π,z⟩ := grid_exists V
  obtain ⟨f,w⟩ := m
  obtain ⟨d,h⟩ := decoder_exists V Q π f
  obtain ⟨_,b⟩ := V.relate P (C V) (push d (V.env V.omega))
    (fun s => ∃ R, V.atPair (s 2) (s 1) R ∧ ∀ x, V.mem x (s 0) ↔
      ∃ i, V.mem i (s 3) ∧ V.atPair R i x) (by int16410)
  apply disjoint_codes b
  · intro p i
    obtain ⟨c,a⟩ := u _ i
    obtain ⟨R,l⟩ := roster_exists c
    obtain ⟨r,r₀,wr⟩ := write_real z f R
    have eq := recover_roster ⟨z,w⟩ h a l r₀ wr
    obtain ⟨_,_,m⟩ := h.1
    exact ⟨_,r₀,R,eq ▸ (m.2 _ r₀).2,l.range_eq⟩
  rintro p q r _ _ _ ⟨R,i,j⟩ ⟨S,k,l⟩
  obtain ⟨_,_,m⟩ := h.1
  obtain rfl := (map_at m (x := r) i).symm.trans (map_at m (x := r) k)
  exact V.laws.ext _ _ fun x => (j x).trans (l x).symm

theorem first_size (V : ZFCModel.{0}) : V.AtMost (pres V).carrier (C V) := by
  obtain ⟨X,j⟩ := V.cartesian (C V) (C V)
  apply family_reals (square_reals j)
  intro p b
  have y : Valid V p := ((pres V).valid _).mp b
  obtain ⟨A,c,_,m⟩ := asMap y
  refine ⟨?_,fun _ h => (j _).mpr (y.1 _ h)⟩
  obtain ⟨_,l⟩ := V.relate p A (V.env p)
    (fun s => ∃ x, s 0 = V.ordered (s 1) x) (by int16410)
  change V.Rel p A _ (fun t i => ∃ x, t = V.ordered i x) at l
  apply ZFCModel.trans (disjoint_codes l _ _) c
  · intro x i
    obtain ⟨z,w,rfl⟩ := m.1 _ i
    exact ⟨_,w,_,rfl⟩
  rintro _ _ a i j _ ⟨x,rfl⟩ ⟨z,rfl⟩
  rw [y.2.1 a x z i j]

theorem triple_size (A : Stock V) (Z : Presentation (tripleOrder A)) :
    V.AtMost Z.carrier (C V) := by
  obtain ⟨X,t⟩ := V.cartesian (pres V).carrier A.Q
  obtain ⟨B,b⟩ := V.cartesian (C V) (C V)
  refine trans (sub_bound ?_) (trans (product_bound t b (first_size V) (carrier_code A))
    (square_reals b))
  intro z i
  obtain ⟨p,a,u,v,_,rfl⟩ := (Z.valid _).mp i
  exact (product_entry t _ _).mpr ⟨((pres V).valid _).mpr u,v⟩

end IU13B2.Dyadic.InternalTree.Rise
