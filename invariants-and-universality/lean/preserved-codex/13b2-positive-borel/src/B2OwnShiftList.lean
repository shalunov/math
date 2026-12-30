import B2OwnShiftTerms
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


theorem wordSystem.list (r : wordSystem V κ J W U N Z F) (m : V.Map f V.omega U) :
    ∃ X, V.sub X κ ∧ V.AtMost X V.omega ∧ ∀ k, V.mem k V.omega →
      risingTuple V (V.app N (V.app f k)) X (V.app Z (V.app f k)) := by
  obtain ⟨D,q⟩ := r.supports
  obtain ⟨_,a⟩ := V.cartesian V.omega V.omega
  obtain ⟨_,b⟩ := V.cartesian V.omega D
  obtain ⟨L,u,_,e⟩ := internal_compose_graph m r.widths a
  obtain ⟨R,v,_,d⟩ := internal_compose_graph m q b
  have z (k) (l : V.mem k V.omega) : V.app L k = V.app N (V.app f k) :=
    map_at u ((e _ _).mpr ⟨_,(m.2 _ l).2,(r.widths.2 _ (m.2 _ l).1).2⟩)
  have y (k) (l : V.mem k V.omega) : V.app R k = V.app Z (V.app f k) :=
    map_at v ((d _ _).mpr ⟨_,(m.2 _ l).2,(q.2 _ (m.2 _ l).1).2⟩)
  have w : supportList V κ L R D := by
    refine ⟨u,v,?_⟩
    intro k l
    rw [z _ l,y _ l]
    exact r.valid _ (m.2 _ l).1
  obtain ⟨X,t,c,g,_⟩ := w.collect
  refine ⟨X,t,c,?_⟩
  intro k l
  rw [← z _ l,← y _ l]
  exact g _ l

theorem wordSystem.realize {g₀ : V.obj} (r : wordSystem V κ J W U N Z F) (m : V.Map f V.omega U)
    (o : V.Ordinal κ) (b : orderedBlock V V.omegaOne J g₀) :
    ∃ X H L, blockPlacement V X J H ∧ V.Map L V.omega W ∧ ∀ k, V.mem k V.omega →
      risingTuple V (V.app N (V.app f k)) X (V.app Z (V.app f k)) ∧
      wordRead V Z F H (V.app f k) (V.app L k) := by
  obtain ⟨X,s,c,t⟩ := r.list m
  obtain ⟨H,p⟩ := b.place o s c
  obtain ⟨_,d⟩ := V.relate V.omega W (push f (push Z (push F (V.env H)))) (fun s =>
    ∃ x, V.atPair (s 2) (s 0) x ∧ wordRead V (s 3) (s 4) (s 5) x (s 1))
    (by unfold wordRead shortComposite; sets16410)
  change V.Rel V.omega W _ (fun k y => ∃ x, V.atPair f k x ∧ wordRead V Z F H x y) at d
  obtain ⟨L,u,l⟩ := select d (by
    intro k a
    obtain ⟨y,w,q,_⟩ := r.read (m.2 _ a).1 p (t _ a)
    exact ⟨y,w,_,(m.2 _ a).2,q⟩)
  refine ⟨X,H,L,p,u,?_⟩
  intro k a
  obtain ⟨x,v,z⟩ := l k a
  exact ⟨t _ a,(map_at m v).symm ▸ z⟩

end IU13B2.Dyadic.InternalTree.Loom
