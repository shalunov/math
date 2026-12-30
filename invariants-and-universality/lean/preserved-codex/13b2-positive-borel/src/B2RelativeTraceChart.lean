import B2RelativeTracePair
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


theorem transportGraph.fromBelow {g : V.obj} (r : transportGraph V p f i)
    (s : transportGraph V q j g) (m : V.Map p X A) (n : V.Map q A X)
    (l : V.Map j P A) (u : ∀ k x, V.atPair f k x → V.mem x B)
    (sub : V.Map f D X)
    (e : ∀ y x, V.mem y A → V.mem x B → (V.mem y (V.app p x) ↔ V.mem (V.app q y) x)) :
    sameRows V g j f i := by
  intro k y a v x b
  obtain ⟨z,t,d⟩ := (s _ _).mp a
  have w := (pair_domain l t).2
  refine ⟨z,t,_,(r _ _).mpr ⟨_,b,(m.2 _ (pair_domain sub b).2).2⟩,?_⟩
  rw [← map_at n d]
  exact (e _ _ w (u _ _ b)).symm

theorem ampleCarrier.ribbon {g h : V.obj} (s : ampleCarrier V η H X)
    (c : chartLists V X) (k₀ : V.mem K (V.app H η)) (m : V.mem f X) (n : V.mem g X)
    (l : localRow V X K D f) (r : localRow V X K P g) (a : localRow V X K U h) :
    localRibbon V X (V.app H η) K D P U f g h := by
  obtain ⟨B,p,q,b,d,x,y⟩ := s.twoRows k₀ m n l r
  have lm := l.map c.trans
  have rm := r.map c.trans
  have am := a.map c.trans
  obtain ⟨i,i₀,i₁⟩ := transportGraph.total d.mid lm
  obtain ⟨j,j₀,j₁⟩ := transportGraph.total d.mid rm
  obtain ⟨z,z₀,z₁⟩ := transportGraph.total d.top am
  have low {D f} (t : V.sub D K) (u : V.Map f D (V.app H η)) : V.mem f (V.app H η) :=
    returnClosed.rank s.large s.base k₀ (V.pair D f) D ((V.laws.pair_spec _ _ _).mpr
      (.inl rfl)) t _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) u
  refine ⟨_,low l.1 i₀,i₀,_,low r.1 j₀,j₀,_,low a.1 z₀,z₀,
    i₁.pair z₁ d.mid d.top lm am x d.above,j₁.pair z₁ d.mid d.top rm am y d.above,?_⟩
  intro C _ v t _ u
  obtain ⟨w,w₀,w₁⟩ := transportGraph.total d.down u
  have wi := (s.stocks _ k₀).rows v w₀
  exact ⟨_,wi,⟨v,c.mapRange wi w₀⟩,i₁.fromBelow w₁ d.mid d.down u x lm d.below,
    j₁.fromBelow w₁ d.mid d.down u y rm d.below⟩

end IU13B2.Dyadic.InternalTree.Loom
