import B2AxisSizeWords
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


theorem regularRoom.measure (h : regularRoom V κ H η)
    (d : V.sub D (V.app H η))
    (p : ∀ x y, V.atPair Z x y ↔ V.mem x D ∧ V.mem y D ∧ ActualAttemptExtends V x y)
    (o : V.Ordinal θ) (m : V.Map r D θ)
    (u : ∀ x y, V.mem x D → V.mem y D → V.atPair Z x y → V.mem (V.app r x) (V.app r y)) :
    ∃ Z' θ' r', fixedMeasure V (V.app H κ) D Z' θ' r' := by
  obtain ⟨α,f,a,b,c,t⟩ := fixedCompress o m
  have w := h.rank
  have dm := rank_subset_mem w.levelsOk (column_level w.levelsOk h.lower) d
  have e : V.mem α κ := (V.ord_compare a w.ord).resolve_left fun g =>
    h.space (ZFCModel.trans (sub_bound g) (ZFCModel.trans (fixedBoundOnto b c) (sub_bound d)))
  have i := w.levelsOk.ordinals w.ord (at_top _ _) _ e
  obtain ⟨A,s⟩ := V.cartesian D D
  obtain ⟨z,l⟩ := V.relate D D (V.env Z) (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change V.Rel D D z (V.atPair Z) at l
  have y := rank_subset_mem w.levelsOk (w.product dm dm s)
    (show V.sub z A from fun _ m => (s _).mpr (l.1 _ m))
  refine ⟨_,_,_,dm,y,i,w.function dm i b,a,b,?_,?_⟩
  · intro x s y q
    rw [l.2 _ _ s q,p]
    exact ⟨fun r => r.2.2,fun r => ⟨s,q,r⟩⟩
  intro x s g y q j e'
  have xd := (pair_domain b g).1
  have yd := (pair_domain b j).1
  rw [← map_at b g,← map_at b j]
  exact t _ _ xd yd (u _ _ xd yd ((l.2 _ _ xd yd).mp e'))

end IU13B2.Dyadic.InternalTree.Loom
