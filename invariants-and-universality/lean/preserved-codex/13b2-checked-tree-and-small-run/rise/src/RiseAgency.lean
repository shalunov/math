import RiseRequest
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

open Fragment

theorem agency (h : Universe V k χ H) (φ : Formula) (i : V.mem Q H) (j : V.mem R H)
    (E a : V.obj) : Enough V H (fun A => Tuples V A → Agency V φ Q E a R A) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate T H (push Q (push E (push a (V.env R))))
    (fun s => ∃ b D₁ r w, s 0 = V.ordered b w ∧ b = V.ordered D₁ r ∧
      Decides V φ (s 2) (s 3) (s 4) (s 5) D₁ r w (s 1))
    (by repeat first | apply dDecides | apply D.both | apply D.some | apply D.orderedEq)
  obtain ⟨_,u⟩ := V.relate T H (push E (push a (V.env R)))
    (fun s => ∃ b c D₁ r w p, s 0 = V.ordered b c ∧ b = V.ordered D₁ r ∧
      c = V.ordered w p ∧ Offer V φ (s 2) (s 3) (s 4) D₁ r w p (s 1))
    (by repeat first | apply dOffer | apply D.both | apply D.some | apply D.orderedEq)
  apply ((collect t r).both (collect t u)).apply
  rintro A _ ⟨c,g⟩ k D₁ r w y z l
  have yz := k _ _ y z
  constructor
  · obtain ⟨X,m⟩ := V.cut Q (push E (push a (push R (push D₁ (push r (V.env w))))))
      (fun s => (∃ x, Offer V φ (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) x) ∨
        ∀ t, V.atPair (s 1) t (s 0) →
          ¬ ∃ x, Offer V φ (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) t x)
      (by repeat first | apply dOffer | apply D.either | apply D.atPair | apply D.every
                       | apply D.some | apply D.neg | apply D.imp)
    obtain ⟨_,f,_,_,_,_,m₁,m₂,o⟩ := c _ _ yz l
      ⟨X,h.subset i (fun _ n => ((m _).mp n).1),_,_,_,_,rfl,rfl,m⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m₁
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m₂
    exact ⟨_,f,o⟩
  rintro p n ⟨x,b⟩
  have hx : V.mem x H := by
    obtain ⟨_,_,_,_,d,_⟩ := b
    exact h.transitive _ j _ d.1
  obtain ⟨_,f,_,_,_,_,_,_,m₁,m₂,m₃,o⟩ := g _ _ yz (k _ _ l n)
    ⟨x,hx,_,_,_,_,_,_,rfl,rfl,rfl,b⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m₁
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m₂
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m₃
  exact ⟨_,f,o⟩

end IU13B2.Dyadic.InternalTree.Rise
