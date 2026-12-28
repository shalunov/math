import TreeSyntax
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

open StemCode

theorem stems_count (k : ValidStems W S) : Count V S := by
  obtain ⟨_,r,_,c⟩ := rounded_bank W
  exact finite_subsets c (fun _ m => valid_sub k r m)

theorem lists (V : ZFCModel.{0}) :
    ∃ A, Count V A ∧ ∀ m w u, V.mem m V.omega → V.mem w V.omega →
      V.Map u m (C V) → Pad V w u → V.mem u A := by
  obtain ⟨B,r,z⟩ := words V
  obtain ⟨P,p⟩ := V.cartesian V.omega B
  obtain ⟨A,h⟩ := family_exists V P
  refine ⟨_,finite_subsets (count_product p (V.refl_bound _) z) (fun _ m => (h _).mp m),?_⟩
  intro m w u a b g e
  apply (h _).mpr
  constructor
  · intro t n
    obtain ⟨i,k,rfl⟩ := g.1 _ n
    exact (p _).mpr ⟨_,_,small a _ k,(r _).mpr ⟨_,b,e _ _ n⟩,rfl⟩
  obtain ⟨R,d⟩ := V.relate u m (V.env m)
    (fun z => ∃ y, z 0 = V.ordered (z 1) y) (by int16410)
  change V.Rel u m R (fun x y => ∃ z, x = V.ordered y z) at d
  apply finite_of_le (disjoint_codes d ?_ ?_) a
  · intro x n
    obtain ⟨_,k,l⟩ := g.1 _ n
    exact ⟨_,k,_,l⟩
  rintro _ _ i b c _ ⟨y,rfl⟩ ⟨z,rfl⟩
  exact congrArg (V.ordered i) ((map_at g (x := i) (y := y) b).symm.trans (map_at g c))

theorem container (c : Count V S) :
    ∃ H, Count V H ∧ ∀ z, Node V V.omega (C V) S a f B₀ z → V.mem z H := by
  obtain ⟨A,b,d⟩ := lists V
  obtain ⟨I,i⟩ := V.cartesian S V.omega
  obtain ⟨J,j⟩ := V.cartesian V.omega V.omega
  obtain ⟨K,k⟩ := V.cartesian A A
  obtain ⟨L,l⟩ := V.cartesian J K
  obtain ⟨H,h⟩ := V.cartesian I L
  refine ⟨H,count_product h (count_product i c (V.refl_bound _))
    (count_product l (V.omega_square j) (count_product k b b)),?_⟩
  rintro _ ⟨s,m,n,w,u,v,rfl,g⟩
  exact (h _).mpr ⟨_,_,(i _).mpr ⟨_,_,g.stem,g.arity,rfl⟩,
    (l _).mpr ⟨_,_,(j _).mpr ⟨_,_,g.level,g.width,rfl⟩,
      (k _).mpr ⟨_,_,d _ _ _ g.arity g.width g.inputs g.padX,
        d _ _ _ g.arity g.width g.labels g.padY,rfl⟩,rfl⟩,rfl⟩

theorem search (a f B₀ : V.obj) (k : ValidStems W S) :
    ∃ T E, Search V S a f B₀ T E ∧ Count V T ∧ Count V E := by
  obtain ⟨H,c,b⟩ := container (a := a) (f := f) (B₀ := B₀) (stems_count k)
  obtain ⟨T,t⟩ := V.cut H (push V.omega (push (C V) (push S (push a (push f (V.env B₀))))))
    (fun e => Node V (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 0)) (dNode V 1 2 3 4 5 6 0)
  obtain ⟨E,l⟩ := V.relate T T (V.env T) (fun e => Step V (e 0) (e 1)) (dStep V 0 1)
  have ct : Count V T := ZFCModel.trans (sub_bound fun _ a => ((t _).mp a).1) c
  obtain ⟨X,x⟩ := V.cartesian T T
  have sub : V.sub E X := fun _ h => (x _).mpr (l.1 _ h)
  exact ⟨T,E,⟨fun z => (t _).trans (and_iff_right_of_imp (b z)),l⟩,
    ct,ZFCModel.trans (sub_bound sub) (count_product x ct ct)⟩

end IU13B2.Dyadic.InternalTree
