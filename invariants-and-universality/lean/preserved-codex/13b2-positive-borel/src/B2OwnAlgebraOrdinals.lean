import B2OwnAlgebraFour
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


theorem wordStretch.ordinal (r : wordStretch V κ J W U N Z F A T π) (u : V.mem x U)
    (h : ∀ X H a, blockPlacement V X J H → wordSample V U Z F X H x a → V.Ordinal a) :
    V.Ordinal (V.app π x) := by
  obtain ⟨_,l⟩ := r.block
  have t := r.tr _ (r.map.2 _ u).1
  refine ⟨?_,fun _ a _ b _ c => r.four u h a b c,?_⟩
  · intro a d b e
    obtain ⟨i,m,rfl⟩ := r.onto _ (t _ d)
    obtain ⟨j,n,rfl⟩ := r.onto _ (r.tr _ (r.map.2 _ m).1 _ e)
    obtain ⟨_,_,_,_,_,p,c,f,g⟩ := r.towordSystem.triple r.ord l u m n
    exact (r.edge _ _ _ _ _ _ p g c).mpr ((h _ _ _ p c).1
      _ ((r.edge _ _ _ _ _ _ p f c).mp d) _ ((r.edge _ _ _ _ _ _ p g f).mp e))
  intro a b d e
  obtain ⟨i,m,rfl⟩ := r.onto _ (t _ d)
  obtain ⟨j,n,rfl⟩ := r.onto _ (t _ e)
  obtain ⟨_,_,_,_,_,p,c,f,g⟩ := r.towordSystem.triple r.ord l u m n
  rw [r.equal _ _ _ _ _ _ p f g,r.edge _ _ _ _ _ _ p f g,r.edge _ _ _ _ _ _ p g f]
  exact (h _ _ _ p c).2.2 _ _ ((r.edge _ _ _ _ _ _ p f c).mp d)
    ((r.edge _ _ _ _ _ _ p g c).mp e)

theorem wordLetters.ordinal (l : wordLetters V κ J U Z F L)
    (r : wordStretch V κ J W U N Z F A T π) (d : V.mem i κ) :
    V.Ordinal (V.app π (V.app L i)) :=
  r.ordinal (l.map.2 _ d).1 fun _ _ _ p a =>
    ord_mem r.ord (r.sub _ (pair_domain p.map (l.read i d _ _ _ p a)).2)

theorem wordLetters.order (l : wordLetters V κ J U Z F L)
    (r : wordStretch V κ J W U N Z F A T π) (d : V.mem i κ) (e : V.mem j κ) (k : V.mem i j) :
    V.mem (V.app π (V.app L i)) (V.app π (V.app L j)) := by
  obtain ⟨_,q⟩ := r.block
  have u := (l.map.2 _ d).1
  obtain ⟨_,_,_,_,_,p,a,b,_⟩ := r.towordSystem.triple r.ord q u (l.map.2 _ e).1 u
  have yi := l.read _ d _ _ _ p a
  have yj := l.read _ e _ _ _ p b
  rw [r.edge _ _ _ _ _ _ p a b,←map_at p.map yi,←map_at p.map yj]
  exact p.order _ _ (pair_domain p.map yi).1 (pair_domain p.map yj).1 k

end IU13B2.Dyadic.InternalTree.Loom
