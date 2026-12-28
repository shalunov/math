import RiseSeed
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


def Guard (V : ZFCModel.{0}) (o A : V.obj) :=
  V.AtMost A o ∧ V.mem o A ∧ Tuples V A

def Propagate (V : ZFCModel.{0}) (P L a A : V.obj) :=
  ∀ Q R, Cut V P a Q → Cut V P (V.succ a) R → Lift V Q R L a A

theorem cut_unique (d : Cut V P a Q) (e : Cut V P a R) : Q = R :=
  V.laws.ext _ _ fun _ => (d _).trans (e _).symm

theorem coord_rule (sys : Construction.System V P L T D₀ φ₀ ψ₀)
    (ha : V.mem a V.omegaTwo) (h : Universe V k χ H)
    (i : V.mem P H) (j : V.mem Y H) (d : Supplies V P Y) :
    Enough V H (fun A => Guard V V.omega A → Propagate V P L a A) := by
  obtain ⟨Q,x⟩ := cut_exists V P a
  obtain ⟨R,y⟩ := cut_exists V P (V.succ a)
  have q := h.subset i (fun _ t => ((x _).mp t).1)
  have r := h.subset i (fun _ t => ((y _).mp t).1)
  obtain ⟨S,s,c,u⟩ := d Q (fun _ t => ((x _).mp t).1)
  obtain ⟨B,b,e⟩ := count_union c (Cross.single_count V Q)
  have sub : V.sub B H := by
    intro z m
    rcases (e _).mp m with n|n
    · exact h.transitive _ (h.transitive _ j _ s) _ n
    exact (((V.laws.pair_spec _ _ _).mp n).elim id id).symm ▸ q
  obtain ⟨φ,f⟩ := code_request
  let M := Cross.graph (Cross.cut_order sys.iter.orderOn x)
  apply ((include_all sub b).both ((agency h φ q r M.edges a).both (launch h q r a))).apply
  rintro A _ ⟨z,ops,l⟩ ⟨w,v,t⟩ Q' R' hx hy
  obtain rfl := cut_unique x hx
  obtain rfl := cut_unique y hy
  have h₀ := z v
  have aq := h₀ _ ((e _).mpr (.inr ((V.laws.pair_spec _ _ _).mpr (.inl rfl))))
  have sa : V.sub S A := fun _ m => h₀ _ ((e _).mpr (.inl m))
  exact real_lift sys ha x y f w (ops t) (enlarge_seed u sa) (l aq)

def BoundRule (V : ZFCModel.{0}) (o H P L a f : V.obj) :=
  (∀ x y, V.mem x H → V.mem y H → ∀ A,
    (∀ z, V.mem z A ↔ V.mem z H ∧ V.atPair f (V.ordered x y) z) → V.AtMost A o) ∧
  ∀ A, V.sub A H → Closed V H f A → Guard V o A → Propagate V P L a A

end IU13B2.Dyadic.InternalTree.Rise
