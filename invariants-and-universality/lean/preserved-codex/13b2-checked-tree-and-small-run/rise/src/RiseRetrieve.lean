import RiseDemand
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

theorem retrieval (h : Universe V k χ H) (i : V.mem P H) (L : V.obj) :
    Enough V H (fun A => Tuples V A → Retrieval V P L A) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,b⟩ := V.relate T H (push P (V.env L)) (fun s =>
    ∃ u a d D, s 0 = V.ordered u D ∧ u = V.ordered a d ∧ Projected V (s 2) (s 3) a d D (s 1))
    (by unfold Projected early support BelowOffer Fits Bank13B2.Prefix Bank13B2.common; int16410)
  obtain ⟨_,r⟩ := V.relate T H (V.env L) (fun s =>
    ∃ u v a d D y, s 0 = V.ordered u v ∧ u = V.ordered a d ∧ v = V.ordered D y ∧
      BelowOffer V (s 2) a d D y (s 1)) (by unfold BelowOffer Fits Bank13B2.Prefix; int16410)
  apply ((Fragment.collect t b).both (Fragment.collect t r)).apply
  rintro A _ ⟨m,n⟩ pairs a d D j l p c
  obtain ⟨B,y⟩ := V.cut P (push P (push L (push a (push d (V.env D))))) (fun s =>
    early V (s 0) (s 3) ∧ ((∃ r, BelowOffer V (s 2) (s 3) (s 4) (s 5) (s 0) r) ∨
      ¬Bank13B2.common V (s 1) (s 2) (s 0) (s 4)))
    (by unfold early support BelowOffer Fits Bank13B2.Prefix Bank13B2.common; int16410)
  obtain ⟨X,z,_,_,_,_,e,g,u⟩ := m _ _ (pairs _ _ j l) p
    ⟨B,h.subset i (fun _ v => ((y _).mp v).1),_,_,_,_,rfl,rfl,y⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) g
  refine ⟨X,z,u,?_⟩
  rintro w k ⟨q,t₀⟩
  obtain ⟨_,s,_,_,_,_,_,_,g',p',f,t'⟩ := n _ _ (pairs _ _ j l) (pairs _ _ p k)
    ⟨q,h.transitive _ i _ (c _ t₀.1),_,_,_,_,_,_,rfl,rfl,rfl,t₀⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) g'
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) p'
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) f
  exact ⟨_,s,t'⟩

theorem projected_dense (it : Iteration V P L T D₀) (ha : V.mem a V.omegaTwo)
    (l : Cut V P a Q) (d₀ : V.mem d P) (k : DenseOn V P L D)
    (u : Projected V P L a d D X) : DenseOn V Q L X := by
  refine ⟨fun _ v => (l _).mpr ⟨((u _).mp v).1,((u _).mp v).2.1⟩,?_⟩
  intro x m
  obtain ⟨i,e⟩ := (l _).mp m
  by_cases c : Bank13B2.common V P L x d
  · obtain ⟨z,z₀,b,t⟩ := c
    obtain ⟨r,r₀,f⟩ := k.2 _ z₀
    obtain ⟨y,h⟩ := prefix_exists V r a
    obtain ⟨v,_,s,_⟩ := it.projections.restrict _ ha _ _ (k.1 _ r₀) h
    exact ⟨y,(u _).mpr ⟨v,prefix_early h,.inl ⟨r,r₀,it.transitive _ _ _ (k.1 _ r₀) z₀ d₀ f t,
      _,h,it.orderOn.refl _ v⟩⟩,s _ i e (it.transitive _ _ _ (k.1 _ r₀) z₀ i f b)⟩
  exact ⟨x,(u _).mpr ⟨i,e,.inr c⟩,it.orderOn.refl _ i⟩

theorem next_label (it : Iteration V P L T D₀) (ha : V.mem a V.omegaTwo)
    (l : Cut V P a Q) (d₀ : V.mem d P) (k : DenseOn V P L D)
    (m : Reading.Master V Q L A b) (c : Retrieval V P L A)
    (i : V.mem a A) (v : V.mem d A) (w : V.mem D A)
    (n : V.mem y Q) (e : V.atPair L y b) (g : Fits V L a y d) :
    ∃ t r, V.mem t Q ∧ V.atPair L t y ∧ V.mem r A ∧ BelowOffer V L a d D t r := by
  obtain ⟨X,x,u,f⟩ := c a d D i v w k.1
  obtain ⟨s,z,j,t,t₀,ty,ts⟩ := m.2 X x (projected_dense it ha l d₀ k u) _ n e
  have ty₀ := ((l _).mp t₀).1
  have o := ord_mem V.laws.omegaTwo_spec.1.1 ha
  have sd : Bank13B2.common V P L s d := by
    obtain ⟨r,pr,p⟩ := fits_down it o d₀ ((l _).mp n).1 ty₀ ty g
    obtain ⟨_,l',h',k'⟩ := past it d₀ ha l pr t₀ p
    exact ⟨_,l',it.transitive _ _ _ l' ty₀ ((u _).mp j).1 k' ts,h'⟩
  obtain ⟨r,r₁,r₂,r₃,r₄⟩ := f _ z (((u _).mp j).2.2.resolve_right (fun no => no sd))
  exact ⟨_,_,t₀,ty,r₁,r₂,r₃,fits_down it o (k.1 _ r₂) ((u _).mp j).1 ty₀ ts r₄⟩

end IU13B2.Dyadic.InternalTree.Rise
