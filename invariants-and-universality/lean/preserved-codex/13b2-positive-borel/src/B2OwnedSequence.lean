import B2OwnedBack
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


variable {S₀ : returnData V}

theorem ownedBridge.labels (a : ownedBridge V X A k w S₀) (c : chartLists V X)
    (l : V.mem w X) : V.sub S₀.I X := by
  intro z t
  obtain ⟨n,d,m⟩ := ((a.core.labels _).mp t).1
  exact c.tuple d (fixedMapUp (c.trans _ l) m.map)

theorem ownedBridge.sequence (a : ownedBridge V X A k w S₀)
    (p : upperPath V D X j δ W) (c : chartLists V X)
    (l : V.mem w X) (ed : V.mem η δ) (x : widthGuard V X V.omega η)
    (u : V.mem A X) (v : stageLevel V X η A)
    (r : subtreeRoster V X S₀.I S₀.K S₀.E L)
    (m : V.Map b V.omega L) :
    ∃ g, V.Map g V.omega S₀.L ∧ ∀ i j, V.mem i V.omega → V.mem j V.omega → ∀ F flag,
      (ShortExtenderRead V F (V.app b i) (V.app b j) flag ↔
       ShortExtenderRead V F (V.app g i) (V.app g j) flag) := by
  have lx : V.sub L X := by
    intro z y
    obtain ⟨f,s,rfl,d,h⟩ := r.1 _ y
    exact c.insert.pairs c.trans c.omega _ _ d (a.labels c l _ h)
  have t := p.closed b (fixedMapUp lx m)
  obtain ⟨C,hC,cm⟩ := c.mapRange t (fixedMapUp lx m)
  have d := p.shrink _ ed x _ u v _ a.core.domain _ t _ hC cm (r.batch a.unary c m)
  obtain ⟨B,q,e,s⟩ := d.data m r a.unary a.short.classes
  obtain ⟨R,y⟩ := V.relate V.omega S₀.L (push b (V.env q)) (fun s =>
    ∃ x, V.atPair (s 2) (s 0) x ∧ transportCode V (s 3) x (s 1))
      (by unfold transportCode transportGraph; int16410)
  change V.Rel V.omega S₀.L R (fun i y => ∃ x, V.atPair b i x ∧ transportCode V q x y) at y
  obtain ⟨g,g₁,g₂⟩ := select y (fun _ o => by
    obtain ⟨z,m',s'⟩ := (s _ o).2
    exact ⟨_,m',_,(m.2 _ o).2,s'⟩)
  have z {i} (h : V.mem i V.omega) : transportCode V q (V.app b i) (V.app g i) := by
    obtain ⟨_,a,w⟩ := g₂ _ h
    rwa [map_at m a]
  exact ⟨_,g₁,fun _ _ h h' => e.read (z h) (z h') (s _ h).1 (s _ h').1⟩

end IU13B2.Dyadic.InternalTree.Loom
