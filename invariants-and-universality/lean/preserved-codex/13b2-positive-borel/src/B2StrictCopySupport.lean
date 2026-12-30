import B2StrictCopyChoiceAt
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


structure selectedSupport (V : ZFCModel.{0}) (X B j K Y N e I ℓ : V.obj) : Prop where
  source : strictCarrier V X
  high : strictCarrier V B
  arrow : Elementary V X B j
  domain : V.mem K X
  small : boundedStock V X K
  pure : fixedPure V K
  issuer : chartLists V Y
  target : V.isTrans N
  image : Elementary V Y N e
  names : V.mem I Y
  seeds : ∀ a, V.mem a I ↔ DistinctFiniteSeed V ℓ a
  cover : ∀ a, V.mem a I → V.mem (V.app e a) (V.app j K)

variable (r₀' : selectedSupport V X B j K Y N e I ℓ)

include r₀' in
theorem selectedSupport.merge (m : V.mem a I) (n : V.mem b I) :
    ∃ t r s, V.mem t I ∧ V.mem r X ∧ V.mem s X ∧
      fixedProjection V (V.app j r) (V.app e t) (V.app e a) ∧
      fixedProjection V (V.app j s) (V.app e t) (V.app e b) := by
  have a₀ := (r₀'.seeds _).mp m
  have b₀ := (r₀'.seeds _).mp n
  obtain ⟨t,l,u,w⟩ := actual_distinct_seed_merge a₀ b₀.1
  have tm := (r₀'.seeds _).mpr l
  obtain ⟨k,kw,ht⟩ := l.1
  have ty := r₀'.issuer
  have tx := r₀'.source.close.lists r₀'.source.trans
  have one {x} (h : DistinctFiniteSeed V ℓ x) (o : ∀ y, RangeSeen V x y → RangeSeen V t y) :
      ∃ d, V.mem d X ∧ fixedProjection V (V.app j d) (V.app e t) (V.app e x) := by
    obtain ⟨n,nw,g⟩ := h.1
    obtain ⟨d,q,_,z⟩ := actual_distinct_seed_positions g.map ht.map h.2 l.2 o
    have p' := fixedMapUp (V.omega_ord.1 _ kw) q
    have dx := tx.tuple nw (fixedMapUp (tx.trans _ tx.omega) p')
    have dy := ty.tuple nw (fixedMapUp (ty.trans _ ty.omega) p')
    have xt := ty.trans _ r₀'.names _ ((r₀'.seeds _).mpr h)
    have yt := ty.trans _ r₀'.names _ tm
    have g₁ : fixedProjection V (V.app e d) (V.app e t) (V.app e x) :=
      ((innerEmbedding.ofFull r₀'.image ty.trans r₀'.target).read
        (fixedProjection.ticket V 0 1 2) (push d (push t (V.env x)))
        (by rintro (_|_|i); exact dy; exact yt; exact xt)).mp (fixedProjection.ofPosition z q g.map ht.map)
    rw [chartPathPush r₀'.image ty.trans r₀'.target ty.omega dy nw p'] at g₁
    exact ⟨d,dx,by rw [chartPathPush r₀'.arrow tx.trans r₀'.high.trans tx.omega dx nw p']; exact g₁⟩
  obtain ⟨r,d,v⟩ := one a₀ u
  obtain ⟨s',d',v'⟩ := one b₀ w
  exact ⟨_,_,_,tm,d,d',v,v'⟩

end IU13B2.Dyadic.InternalTree.Loom
