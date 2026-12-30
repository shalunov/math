import B2CofinalLiteral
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.selection (a₁ : V.mem a I) (u : V.mem g₀ A)
    (t : ∃ y, V.atPair (V.app f g₀) a y) :
    ∃ D g, fiberIndex V I K f a D ∧ V.mem g A ∧ V.Map g D A ∧ V.sub (V.app f g) (V.app f g₀) := by
  obtain ⟨D,s'⟩ := V.cut K (V.env g₀) (fun s => ∃ y, V.atPair (s 1) (s 0) y) (by int16410)
  change ∀ x, V.mem x D ↔ V.mem x K ∧ ∃ y, V.atPair g₀ x y at s'
  have k : V.sub D K := fun _ z => ((s' _).mp z).1
  have r : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      (∃ y, V.atPair (s 1) x y) → V.mem x (s 2)) := by
    apply relativeTicket.inside
    exact relativeTicket.imp (relativeTicket.outExists _ _ _) (relativeTicket.mem _ _ _)
  have z := c₀.base
  have el := innerEmbedding.ofFull z.arrow z.source z.target
  have dx := c₀.lowSubset k
  have hit := (el.read r (push K (push g₀ (V.env D))) (by
    rintro (_|_|_); exact z.small; exact u; exact dx)).mp
      (fun _ v h => (s' _).mpr ⟨v,h⟩) _ (z.cover _ a₁) t
  obtain ⟨R,v⟩ := V.relate D A (V.env g₀) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  have low : V.mem (twiceUnion V g₀) A := by
    rw [c₀.first] at u ⊢
    exact rank_union_mem c₀.low c₀.col (rank_union_mem c₀.low c₀.col u)
  obtain ⟨g,m,n⟩ := select v (by
    intro x h
    obtain ⟨y,e⟩ := ((s' _).mp h).2
    exact ⟨_,z.source _ low _ (twiceUnion.right e),e⟩)
  have y : V.mem g A := by
    rw [c₀.first] at m ⊢
    exact returnClosed.rank c₀.low c₀.col (c₀.first ▸ z.small) (V.pair D g)
      _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) k _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) m
  refine ⟨_,_,⟨a₁,k,hit⟩,y,m,(el.read (relativeTicket.sub V 0 1) (push g (V.env g₀))
    (by rintro (_|_); exact y; exact u)).mp ?_⟩
  intro x h
  obtain ⟨i,j₀,rfl⟩ := m.1 _ h
  exact n _ j₀


end IU13B2.Dyadic.InternalTree.Loom
