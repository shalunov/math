import B2SubtreeTransport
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


def subtreeRead (V : ZFCModel.{0}) (A B f I : V.obj) :=
  ∀ y, V.mem y B →
    (∃ x, V.mem x A ∧ V.atPair f x y) ∨
      ∃ g, V.mem g A ∧ ∃ t, V.mem t I ∧ V.mem t B ∧
        ∃ h, V.atPair f g h ∧ V.atPair h t y ∧ ∀ z b, V.atPair h z b → z = t → b = y

theorem subtreeRead.iff (p : V.Map f A B) :
    subtreeRead V A B f I ↔ NominalSpan V A B f I := by
  constructor
  · intro h y m
    rcases h _ m with ⟨x,w,z⟩|⟨g,u,t,r,q,h₀,s,v,k⟩
    · exact .inl ⟨x,w,map_at p z⟩
    rw [← map_at p s] at v k
    exact .inr ⟨g,t,u,r,q,v,fun _ b => k _ _ b rfl⟩
  intro h y m
  rcases h _ m with ⟨x,w,rfl⟩|⟨g,t,u,r,q,v,k⟩
  · exact .inl ⟨x,w,(p.2 _ w).2⟩
  exact .inr ⟨g,u,t,r,q,_,(p.2 _ u).2,v,fun _ _ b z => k _ (z ▸ b)⟩

theorem subtreeRead.shift (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (a : V.mem A X) (b : V.mem B X) (p : V.mem f X) (i : V.mem I X)
    (m : V.Map f A B) (s : NominalSpan V A B f I) :
    NominalSpan V (V.app j A) (V.app j B) (V.app j f) (V.app j I) := by
  have r : relativeTicket V (fun _ t => subtreeRead V (t 0) (t 1) (t 2) (t 3)) := by
    unfold subtreeRead
    repeat' first | apply relativeTicket.inside | apply relativeTicket.either |
      apply relativeTicket.hit | apply relativeTicket.both | apply relativeTicket.output |
      apply relativeTicket.mem | apply relativeTicket.atPair | apply relativeTicket.eachEdge |
      apply relativeTicket.imp | apply relativeTicket.eq
  apply (subtreeRead.iff (elementary_literal_map_image e tx ty a b p m)).mp
  exact ((innerEmbedding.ofFull e tx ty).read r (push A (push B (push f (V.env I))))
    (by rintro (_|_|_|n); exact a; exact b; exact p; exact i)).mp ((subtreeRead.iff m).mpr s)

end IU13B2.Dyadic.InternalTree.Loom
