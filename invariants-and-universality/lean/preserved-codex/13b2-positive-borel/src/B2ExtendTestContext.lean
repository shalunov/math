import B2ExtendTestLeast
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

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


/-- A single internal arity, together with the least simultaneous relation. -/
structure testContext (V : ZFCModel.{0}) (n X Y U W H : V.obj) : Prop where
  left : codes V n X U
  right : codes V n Y W
  family : foldLeast V n X Y U W H

def rowAssertion (V : ZFCModel.{0}) (U W H : V.obj) (P Q : V.obj → Prop) :=
  ∃ D E, V.atPair H D E ∧ (∀ s, V.mem s U → (V.mem s D ↔ P s)) ∧
    ∀ t, V.mem t W → (V.mem t E ↔ Q t)

theorem testContext.algebra (c : testContext V n X Y U W H) :
    IU13B1.Large.Closed V n X Y U W H := c.family.algebra c.left c.right

theorem testContext.atomic (c : testContext V n X Y U W H)
    (l : V.mem i n) (r : V.mem j n) (b : Bool) :
    rowAssertion V U W H (fun s => testAt V b (V.app s i) (V.app s j))
      (fun t => testAt V b (V.app t i) (V.app t j)) := by
  cases b
  · obtain ⟨D,f⟩ := Emb.atom_set c.left l r False
    obtain ⟨E,g⟩ := Emb.atom_set c.right l r False
    refine ⟨_,_,c.algebra.atoms _ _ l r _ _ (.inr ⟨f,g⟩),?_,?_⟩
    · intro s k; rw [f]; simp [k,testAt]
    intro s k; rw [g]; simp [k,testAt]
  obtain ⟨D,f⟩ := Emb.atom_set c.left l r True
  obtain ⟨E,g⟩ := Emb.atom_set c.right l r True
  refine ⟨_,_,c.algebra.atoms _ _ l r _ _ (.inl ⟨f,g⟩),?_,?_⟩
  · intro s k; rw [f]; simp [k,testAt]
  intro s k; rw [g]; simp [k,testAt]

variable {C₁ C₂ D₁ D₂ : V.obj → Prop}

theorem rowAssertion.congr (h : rowAssertion V U W H C₁ C₂)
    (a : ∀ s, V.mem s U → (C₁ s ↔ D₁ s)) (b : ∀ t, V.mem t W → (C₂ t ↔ D₂ t)) :
    rowAssertion V U W H D₁ D₂ := by
  obtain ⟨_,_,r,l,m⟩ := h
  exact ⟨_,_,r,fun _ e => (l _ e).trans (a _ e),fun _ e => (m _ e).trans (b _ e)⟩

end IU13B2.Dyadic.InternalTree.Loom
