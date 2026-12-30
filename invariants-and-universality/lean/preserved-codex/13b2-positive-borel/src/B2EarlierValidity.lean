import B2EarlierGraphs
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


/-- A directory may issue at a point outside the range. Import the
    entire family of bounded formula tests on its literal graph before
    reading a particular moved pair. -/
theorem earlierGraphs.moved (p : earlierGraphs V A D P)
    (e : innerEmbedding V X Y j) (a : V.mem A X) (z : V.mem P X)
    (r : V.atPair (V.app j P) B f) (m : V.isTrans A) :
    innerEmbedding V (V.app j A) B f := by
  obtain ⟨b,g⟩ := p.maps e a z r
  have l (φ : Formula) (s : Nat → V.obj) (w : ∀ i, V.mem (s i) (V.app j A)) :
      innerTruth V (V.app j A) φ s ↔ innerTruth V B φ (V.app f ∘ s) := by
    obtain ⟨n,h⟩ := innerWidth V φ
    have t : relativeTicket V (fun _ s => ∀ b f, V.atPair (s 0) b f →
        ∀ x y, V.atPair f x y → subtreeLaw V (s 1) b f φ n (V.env x) (V.env y)) := by
      apply relativeTicket.eachEdge
      apply relativeTicket.eachEdge
      exact subtreeLaw.ticket V φ n 5 3 2 (fun _ => 1) (fun _ => 0)
    have q : ∀ b f, V.atPair (V.app j P) b f →
        ∀ x y, V.atPair f x y → subtreeLaw V (V.app j A) b f φ n (V.env x) (V.env y) := by
      apply (e.read t (push P (V.env A)) (by rintro (_|n); exact z; exact a)).mp
      intro b f v x y xy
      obtain ⟨_,_,s,t₀⟩ := (p _ _).mp v
      rw [← map_at t₀.1 xy]
      exact (innerEmbedding.ofFull t₀ m s).bind φ n (V.env x) (fun _ => (pair_domain t₀.1 xy).1)
    obtain ⟨a',b',i,_,o⟩ := subtreeLaw.apply (s:=s) (t:=V.app f ∘ s) n _ _
      (q _ _ r _ _ (g.2 _ (w 0)).2) (fun i _ => (g.2 _ (w i)).2)
    exact (h _ _ _ (fun i' h' => (i _ h').1.symm)).trans
      (o.trans (h _ _ _ (fun i' h' => (i _ h').2)))
  refine ⟨e.transitive a m,b,g,?_,l⟩
  intro x y i k t
  exact (l (.eq 0 1) (push x (V.env y)) (by rintro (_|j); exact i; exact k)).mpr t

end IU13B2.Dyadic.InternalTree.Loom
