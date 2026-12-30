import B2SpanBoundRead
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


theorem singleRow.bounded (h : V.Cofinality δ δ) (sm : IU13B1.Large.Small V δ K)
    (g₁ : V.obj) :
    ∃ β, V.mem β δ ∧ ∀ s, V.mem s K → ∀ y, V.mem y δ → singleRow V g₁ s y → V.mem y β := by
  obtain ⟨D,d⟩ := V.cut K (push δ (V.env g₁))
    (fun t => ∃ y, V.mem y (t 1) ∧ singleRow V (t 2) (t 0) y) (by unfold singleRow; sets16410)
  change ∀ x, V.mem x D ↔ V.mem x K ∧ ∃ y, V.mem y δ ∧ singleRow V g₁ x y at d
  obtain ⟨R,r⟩ := V.relate D δ (V.env g₁)
    (fun t => singleRow V (t 2) (t 0) (t 1)) (by unfold singleRow; sets16410)
  change V.Rel D δ R (singleRow V g₁) at r
  obtain ⟨f,m,w⟩ := select r (fun x u => ((d _).mp u).2)
  obtain ⟨α,a,u⟩ := sm
  obtain ⟨β,b,p⟩ := regularSmallImage h a
    (ZFCModel.trans (sub_bound (show V.sub D K from fun _ z => ((d _).mp z).1)) u) m
  refine ⟨β,b,?_⟩
  intro s e y l z
  have o := (d _).mpr ⟨e,y,l,z⟩
  exact z.2 _ _ (w _ o).1 rfl ▸ p _ o

theorem subtreeCarrier.bounds
    (a : subtreeCarrier V X T i κ ℓ I K Z P E F W q)
    (u : V.sub I (V.app i K)) (k : V.mem K X) (d : V.mem δ X)
    (h : V.Cofinality δ δ) (sm : IU13B1.Large.Small V δ K)
    (y₀ : V.mem y (V.app i δ)) :
    ∃ β, V.mem β δ ∧ V.mem y (V.app i β) := by
  obtain ⟨g,s,m,b,w⟩ := a.point u k (a.target _ (a.arrow.1.2 _ d).1 _ y₀)
  obtain ⟨β,t,r⟩ := singleRow.bounded h sm g
  have law : relativeTicket V (fun _ z => ∀ s, V.mem s (z 0) → ∀ y, V.mem y (z 1) →
      singleRow V (z 2) s y → V.mem y (z 3)) := by
    repeat' first | apply relativeTicket.inside | apply relativeTicket.imp |
      apply singleRow.ticket | apply relativeTicket.mem
  exact ⟨_,t,((innerEmbedding.ofFull a.arrow a.trans a.target).read law
    (push K (push δ (push g (V.env β)))) (by
      rintro (_|_|_|n)
      · exact k
      · exact d
      · exact m
      exact a.trans _ d _ t)).mp r s (u _ b) y y₀ w⟩

end IU13B2.Dyadic.InternalTree.Loom
