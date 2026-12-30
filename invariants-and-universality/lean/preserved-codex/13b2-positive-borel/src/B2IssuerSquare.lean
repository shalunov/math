import B2IssuerAdvance
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (sub : V.sub B V.omega)
    (ib : V.mem i B)
    {a : issuedEdge V (V.app L i) (V.app L j) f}
    (h : scheduledIssuer ι L I J B D i j f r π₀ Q₀ a)
    (cl : seedClosed V a.κ (V.app L i))
    (covers : ∀ v, V.mem v B → V.atPair I v j → TreeStep V I v i)
    (left : V.sub (V.app D i) a.κ) (len : V.app D j = a.ℓ)

variable (lm : V.Map L V.omega U) (root : N₀.Map π₀ (ι.j (V.app L V.empty)) Q₀)
    (pos : CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j i) s₀)
    (cov : seesInterval ι (V.app L i) (V.app D i) s₀)

include orig tr fw sub ib h cl covers len lm root pos cov in
theorem scheduledIssuer.advance_iff
    (z : issuedEdge V (V.app L j) (V.app L k) q) (kb : V.mem k B)
    (jk : V.atPair I j k) (short : StageArrow V J j k q)
    (inside : V.sub z.κ (V.app L j)) (wide : V.sub a.ℓ z.κ)
    (sized : V.sub (V.app D k) z.ℓ) :
    (∃ w, scheduledIssuer ι L I J B D j k q w π₀ Q₀ z) ↔
      V.app z.j (V.app L j) = V.app a.j (V.app L i) ∧
      ∀ x, V.mem x (V.app L i) → V.app z.j (V.app f x) = V.app a.j x := by
  constructor
  · rintro ⟨w,u⟩
    exact h.square orig tr lm fw sub root ib pos cov u
  rintro ⟨eq,sq⟩
  have oi : TreeStep V I V.empty i := by
    have t := pos.2.1
    rw [← ι.zero] at t
    exact t.imp (ι.inj _ _) ((ι.graph _ _ _).mp)
  have oj : TreeStep V I V.empty j := by
    rcases oi with eq|lt
    · exact .inr (eq.symm ▸ h.forward)
    exact .inr (tr _ _ _ lt h.forward)
  have nw := V.laws.infinity.1.1
  have iw := sub _ ib
  have jw := sub _ h.keep
  obtain ⟨w,t⟩ := orig.arrow _ _ nw jw oj
  refine ⟨w,kb,jk,short,inside,sized,by rw [eq]; exact h.target,t,?_,
    h.inheritPast orig sub ib cl covers len wide⟩
  intro x y
  rw [orig.cocycle _ _ _ _ _ _ nw iw jw oi (.inr h.forward) h.initial h.arrow t _ y,
    sq _ ((orig.admissible _ _ _ nw iw oi h.initial).1.2 _ y).1]
  exact h.base _ y


end IU13B2.Dyadic.InternalTree.Loom
