import RiseRoot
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


theorem domain_rule (it : Iteration V P L T D₀) (h : Universe V k χ H) (i : V.mem V.omegaTwo H) :
    Enough V H (fun A => Full V A → ClosedDomains V P A) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,b⟩ := V.relate T H (V.env P) (fun s =>
    ∃ p, s 0 = V.ordered p p ∧ ∀ x, support V p x ↔ V.mem x (s 1)) (by unfold support; int16410)
  apply (Fragment.collect t b).apply
  rintro A _ e w p x p₀ p₁ a
  obtain ⟨R,r,sm,d⟩ := it.supports p p₀
  obtain ⟨Q,q,_,eq,f⟩ := e _ _ p₁ p₁ ⟨R,h.subset i sm,p,rfl,d⟩
  obtain rfl := (ordered_inj (M := V) eq).1
  have l := V.laws.ext Q R fun x => (f x).symm.trans (d x)
  subst Q
  exact w _ q r _ ((d _).mp a)

theorem adjacent_rules (h : Universe V k χ H) (i : V.mem V.omegaTwo H) :
    Enough V H (fun A => ClosedNext V A ∧ ClosedPrev V A) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,b⟩ := V.relate T H (V.env H) (fun s =>
    ∃ p, s 0 = V.ordered p p ∧ s 1 = V.succ p)
    (by apply ZFCModel.D.some; apply ZFCModel.D.both; · int16410
        apply ZFCModel.D.succEq)
  obtain ⟨_,u⟩ := V.relate T H (V.env H) (fun s =>
    ∃ p, s 0 = V.ordered p p ∧ (∀ z, V.mem z (s 1) ↔ ∃ y, V.mem y p ∧ V.mem z y)) (by int16410)
  apply ((Fragment.collect t b).both (Fragment.collect t u)).apply
  rintro A _ ⟨m,n⟩
  constructor
  · intro x v d
    obtain ⟨y,e,_,g,f⟩ := m _ _ d d ⟨_,h.transitive _ i _ (next_coord v),x,rfl,rfl⟩
    obtain rfl := (ordered_inj (M := V) g).1
    exact f ▸ e
  intro x v d
  have l : x = V.sUnion (V.succ x) := by
    apply V.laws.ext
    intro y
    rw [V.laws.union_spec]
    refine ⟨fun e => ⟨x,end_mem V x,e⟩,?_⟩
    rintro ⟨z,z₀,z₁⟩
    rcases (V.mem_succ _ _).mp z₀ with a|rfl
    · exact (ord_mem V.laws.omegaTwo_spec.1.1 v).1 _ a _ z₁
    exact z₁
  obtain ⟨y,e,_,g,f⟩ := n _ _ d d ⟨x,h.transitive _ i _ v,_,rfl,fun z => (show V.mem z x ↔ V.mem z (V.sUnion (V.succ x)) by rw [←l]).trans (V.laws.union_spec _ _)⟩
  obtain rfl := (ordered_inj (M := V) g).1
  have eq := V.laws.ext y x fun z => ((f z).trans (V.laws.union_spec _ _).symm).trans (by rw [←l])
  exact eq ▸ e

end IU13B2.Dyadic.InternalTree.Rise
