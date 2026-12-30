import B2SectionLocalCoincide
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


variable {C C' B' N' J' K' η' μ' ω' Z₃ W₀ : V.obj}
variable (lr : lowerRecord V X Y c e j C B N μ ℓ J' K η)
variable (sel : selectedSupport V X Z b K Y D e J' ℓ)
variable (sq : ∀ z, V.mem z X → V.app b z = V.app j (V.app c z))
variable (d₀ : comparedSpan V X Z b K J' e A' T' p i' F')
include lr sel sq d₀ in
theorem lowerRecord.hit (w : V.mem x B) : V.mem (V.app e x) A' := by
  have a {z} (q : V.mem z C) : V.app b z = V.app e (V.app N z) :=
    (sq _ (sel.source.trans _ lr.cut _ q)).trans (lr.agrees _ q)
  have p₀ := sel.issuer.trans _ lr.output
  have h := innerEmbedding.ofFull sel.image sel.issuer.trans sel.target
  rcases lr.core.span _ w with ⟨u,m,rfl⟩|⟨f,t,u,m,s₀',p₀',z⟩
  · rw [← a m,← d₀.arrows _ (sel.source.trans _ lr.cut _ m)]
    exact (d₀.low.2 _ (d₀.forward.map.2 _ (sel.source.trans _ lr.cut _ m)).1).1
  have a₀' := p₀ _ (lr.core.graph.2 _ u).1
  have p := (h.readPair a₀' (p₀ _ s₀') (p₀ _ w)).mpr p₀'
  have h₀ : relativeTicket V (fun _ s =>
      ∀ t z, V.atPair (s 0) t z → t = s 1 → z = s 2) := by
    repeat' first | apply relativeTicket.eachEdge | apply relativeTicket.imp | apply relativeTicket.eq
  have l : ∀ y r, V.atPair (V.app e (V.app N f)) y r → y = V.app e t → r = V.app e x :=
    (h.read h₀ (push (V.app N f) (push t (V.env x)))
      (by rintro (_|_|n); exact a₀'; exact p₀ _ s₀'; exact p₀ _ w)).mp (by rintro _ _ q rfl; exact z _ q)
  rw [← a u] at p l
  exact (d₀.contains (sel.source.trans _ lr.cut _ u) m p (fun _ v => l _ _ v rfl)).1

include lr sel sq d₀ in
theorem lowerRecord.inverseHit (l : clipLaw V X V.omega) (w : V.mem x A')
    (q : V.mem x (V.app e B)) : ∃ z, V.mem z B ∧ V.atPair e z x := by
  have e₀ := innerEmbedding.ofFull sel.image sel.issuer.trans sel.target
  obtain ⟨_,f,m,D,d,f₀,a,az,bz⟩ := (d₀.space _).mp w
  obtain ⟨g,n,t⟩ := l _ lr.cap lr.height lr.guard _ lr.cut lr.rank _ lr.core.domain _ m _ d f₀
  have eq := (sq _ lr.cut).trans lr.image
  have gx := sel.source.trans _ lr.cut _ n
  have h := innerEmbedding.ofFull sel.arrow sel.source.trans sel.high.trans
  have jg : clipGraph V (V.app b K) (V.app b C) (V.app b f) (V.app b g) :=
    (h.read (clipGraph.ticket V 0 1 2 3) (push K (push C (push f (V.env g))))
      (by rintro (_|_|_|z); exact sel.domain; exact lr.cut; exact m; exact gx)).mp t
  rw [eq] at jg
  have r := jg.2 _ (sel.cover _ az) _ q bz
  have a₁ := jg.1
  rw [sq _ gx,lr.agrees _ n] at r a₁
  obtain ⟨y,u,_,rfl⟩ := e₀.graphRead (e₀.tx _ lr.output _ (lr.core.graph.2 _ n).1)
    (e₀.tx _ lr.labels _ az) r (fun _ p₁ => (map_at a₁ p₁).symm.trans (map_at a₁ r))
  exact ⟨_,(e₀.member u lr.output).mp q,(e₀.map.2 _ u).2⟩

end IU13B2.Dyadic.InternalTree.Loom
