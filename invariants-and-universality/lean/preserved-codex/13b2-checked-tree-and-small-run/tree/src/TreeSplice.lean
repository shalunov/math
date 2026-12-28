import TreeTrans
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

theorem splice (V : ZFCModel.{0}) (a T U : V.obj) :
    ∃ X, Same V a U X ∧ ∀ x, V.mem x a → Same V x T X := by
  obtain ⟨B,l⟩ := V.cut T (V.env a) (fun s =>
    ∃ p x y v, s 0 = V.ordered p y ∧ y = V.ordered x v ∧ V.mem x (s 1)) (by int16410)
  obtain ⟨C',r⟩ := V.cut U (V.env a) (fun s =>
    ∃ p y v, s 0 = V.ordered p y ∧ y = V.ordered (s 1) v) (by int16410)
  let X := V.sUnion (V.pair B C')
  have d := union_iff V B C'
  have left (p x v) (h : Row V B x p v) : Row V T x p v ∧ V.mem x a := by
    obtain ⟨m,_,_,_,_,e,rfl,k⟩ := (l _).mp h
    exact ⟨m,((ordered_inj (M := V) ((ordered_inj (M := V) e).2)).1).symm ▸ k⟩
  have right (p x v) (h : Row V C' x p v) : Row V U x p v ∧ x = a := by
    obtain ⟨m,_,_,_,e,rfl⟩ := (r _).mp h
    exact ⟨m,(ordered_inj (M := V) ((ordered_inj (M := V) e).2)).1⟩
  refine ⟨X,?_,?_⟩
  · intro p v
    constructor
    · intro m
      exact (d _).mpr (.inr ((r _).mpr ⟨m,_,_,_,rfl,rfl⟩))
    intro m
    exact ((d _).mp m).elim (fun b => ((show ¬ V.mem a a from not_self) (left _ _ _ b).2).elim)
      (fun c => (right _ _ _ c).1)
  intro x i p v
  constructor
  · intro m
    exact (d _).mpr (.inl ((l _).mpr ⟨m,_,_,_,_,rfl,rfl,i⟩))
  intro m
  exact ((d _).mp m).elim (fun b => (left _ _ _ b).1)
    (fun c => ((show ¬ V.mem a a from not_self) ((right _ _ _ c).2 ▸ i)).elim)

theorem add_cell (j : Describes Graph ψ₀) (o : V.Ordinal a)
    (f : Run V φ₀ ψ₀ V.omegaTwo V.omega V.empty a T D₀) :
    ∃ X Y, Block V φ₀ ψ₀ V.omegaTwo V.omega V.empty a X Y := by
  obtain ⟨P,E,s⟩ := site V V.omegaTwo V.omega a T D₀
  have h := site_order j o f s
  obtain ⟨O,Z,rfl,rfl⟩ := SyntaxAll.realize h
  obtain ⟨N,n⟩ := choose_name Z φ₀
  obtain ⟨R,r⟩ := choose_name Z ψ₀
  obtain ⟨T',D',d⟩ := Cross.localized Z a N R
  obtain ⟨X,l,u⟩ := splice V a T T'
  obtain ⟨Y,k,v⟩ := splice V a D₀ D'
  have old (x) (i : V.mem x a) : Common V x T D₀ X Y := ⟨u x i,v x i⟩
  refine ⟨X,Y,fun x i => cell_move (f _ i) (fun _ e => old _ (o.1 _ i _ e)) (old _ i),
    _,_,_,_,site_move s old,h,n,r,?_,?_⟩
  · exact fun p t => (l p t).symm.trans ((spec Z d).1 p t)
  exact fun p t => (k p t).symm.trans ((spec Z d).2 p t)
end Construction

end IU13B2.Dyadic.InternalTree
