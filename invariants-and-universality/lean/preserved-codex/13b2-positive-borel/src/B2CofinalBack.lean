import B2FiberActual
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
theorem fiberModel.predecessor (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (k : fiberIndex V I K f b C) (n : V.Map g₁ C X)
    (s' : V.mem g₁ A) (w : V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ b)) :
    ∃ R g, fiberIndex V I K f a R ∧ V.Map g R A ∧ V.mem g A ∧
      fiberValue V p g a = fiberValue V p g₀ a := by
  obtain ⟨Y,y,t,r⟩ := c₀.event i k m n
  obtain ⟨R,v⟩ := V.cut D (push Y (V.env C))
    (fun s => ∃ j, V.mem j (s 2) ∧ V.atPair (s 1) (s 0) j) (by int16410)
  change ∀ x, V.mem x R ↔ V.mem x D ∧ ∃ j, V.mem j C ∧ V.atPair Y x j at v
  have u : V.sub R D := fun _ b => ((v _).mp b).1
  have d : V.sub R K := fun _ b => i.sub _ (u _ b)
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      ∀ z, V.mem z (s 1) → V.atPair (s 2) x z → V.mem x (s 3)) := by
    repeat' first | apply relativeTicket.inside | apply relativeTicket.imp |
      apply relativeTicket.atPair | apply relativeTicket.mem
  have h := c₀.base
  have z := (innerEmbedding.ofFull h.arrow h.source h.target).read rule
    (push D (push C (push Y (V.env R)))) (by
      rintro (_|_|_|l)
      · exact c₀.lowSubset i.sub
      · exact c₀.lowSubset k.sub
      · exact y
      exact c₀.lowSubset d)
  have hit : V.mem a (V.app f R) :=
    z.mp (fun _ l _ e q => (v _).mpr ⟨l,_,e,q⟩) _ i.hit _ k.hit (t.mp w)
  obtain ⟨g,l,e⟩ := chartRestrict m u (fun _ w => w)
  have low : V.mem (twiceUnion V g₁) A := by
    rw [c₀.first] at s' ⊢
    exact rank_union_mem c₀.low c₀.col (rank_union_mem c₀.low c₀.col s')
  have bound : V.Map g R A := by
    refine ⟨l.1,fun x c => ⟨?_,(l.2 _ c).2⟩⟩
    obtain ⟨x',j,j',y'⟩ := (v _).mp c
    rw [e _ c]
    exact h.source _ (h.source _ low _ (twiceUnion.right (n.2 _ j').2)) _
      ((r x j x' j').mp y')
  refine ⟨_,_,⟨i.label,d,hit⟩,bound,?_,c₀.restrict i m l u hit e⟩
  rw [c₀.first] at bound ⊢
  exact returnClosed.rank c₀.low c₀.col (c₀.first ▸ c₀.base.small) (V.pair R g)
    _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) d _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) bound


end IU13B2.Dyadic.InternalTree.Loom
