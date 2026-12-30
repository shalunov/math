import B2KernelRaising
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



def traceCongruence (V : ZFCModel.{0}) (W F : V.obj) :=
  ∀ x y, V.mem x W → V.mem y W →
    (∀ z, V.mem z W → (ShortExtenderRead V F z x false ↔ ShortExtenderRead V F z y false)) →
    ∀ z, V.mem z W → (ShortExtenderRead V F x z false ↔ ShortExtenderRead V F y z false)

theorem subtreeQuotient.congruence (l : Inaccessible V η) (v : levels V η H)
    (c : V.mem K (V.app H η)) (b : subtreeQuotient V (V.app H η) T f I K E F L q)
    (t : V.isTrans T) (h : Inaccessible V σ) (w : levels V σ H')
    (d : V.mem K (V.app H' σ)) (a : subtreeRoster V (V.app H' σ) I K E W) :
    traceCongruence V W F := by
  intro x y i j eq z k
  have u := b.classes
  obtain ⟨B,P,e⟩ := pairedEnvelope.make h w rfl l v c a i j
  obtain ⟨p,r,g,o⟩ := e.charts l v (w.trans h.1.1 (at_top _ _))
  obtain ⟨X,bx,ax⟩ := a.align u l v c o.mid i e.left
  obtain ⟨Y,by',ay⟩ := a.align u l v c o.mid j e.right
  obtain ⟨Z,bz,az⟩ := a.align u l v c o.top k (a.bound k)
  have common (s' : V.obj) (si : V.mem s' L) :
      V.mem (V.app q s') (V.app q X) ↔ V.mem (V.app q s') (V.app q Y) := by
    obtain ⟨r₀,m,n⟩ := u.align a h w d o.down si (u.bound si)
    have down : ∀ a' b' c' d', functionLink V (V.app H η) g b' a' →
        functionLink V B p c' d' → (V.mem a' c' ↔ V.mem b' d') := by
      rintro _ _ _ _ ⟨a',rfl⟩ ⟨b',rfl⟩
      exact (o.below _ _ a' b').symm
    rw [← b.rule si bx,← b.rule si by',← n.reverse.read ax down F,
      ← n.reverse.read ay down F]
    exact eq _ m
  have same : V.app q X = V.app q Y := by
    apply V.laws.ext
    intro r'
    have at' (m : V.mem r' T) : V.mem r' (V.app q X) ↔ V.mem r' (V.app q Y) := by
      obtain ⟨s',s₀,rfl⟩ := b.onto _ m
      exact common _ s₀
    exact ⟨fun m => (at' (t _ (b.map.2 _ bx).1 _ m)).mp m,
      fun m => (at' (t _ (b.map.2 _ by').1 _ m)).mpr m⟩
  have up : ∀ a' b' c' d', functionLink V B p a' b' →
      functionLink V (V.app H' σ) r c' d' → (V.mem a' c' ↔ V.mem b' d') := by
    rintro _ _ _ _ ⟨a',rfl⟩ ⟨b',rfl⟩
    exact (o.above _ _ a' b').symm
  rw [ax.read az up F,ay.read az up F,b.rule bx bz,b.rule by' bz,same]


end IU13B2.Dyadic.InternalTree.Loom
