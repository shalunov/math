import B2SectionHistoryAppend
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


theorem readLag.trans (r : readLag V E X c Y e) (s₀' : readLag V E' Y e Z i)
    (h : V.sub E E') : readLag V E X c Z i := by
  intro x y z t p
  obtain ⟨m,b⟩ := r _ _ z t p
  exact s₀' _ _ m (h _ t) b

theorem readLag.agree (r : readLag V E X c Y e)
    (a : V.Map c X D) (b : V.Map e Y D') (z : V.mem x X)
    (t : V.mem (V.app c x) E) : V.mem x Y ∧ V.app c x = V.app e x := by
  obtain ⟨m,p⟩ := r _ _ z t (a.2 _ z).2
  exact ⟨m,(map_at b p).symm⟩

theorem linkedReading.lag
    (l : linkedReading V Y Q R v e Y' Q' R' U' E' Z ℓ)
    (o : stageMediator V Q Y D v R e)
    (p : stageMediator V Q' Y' D' U' R' E') :
    readLag V (V.app e Z) Y e Y' E' := by
  intro x y u a d
  rw [← map_at o.lift.1 d] at a
  have z := (o.lift.mem_iff u l.oldSet).mp a
  have m := p.graph.target _ l.newSet _ z
  refine ⟨m,?_⟩
  rw [← map_at o.lift.1 d,l.point _ z]
  exact (p.lift.1.2 _ m).2

def risingStock (V : ZFCModel.{0}) (W : V.obj) :=
  ∀ k m E E', V.atPair W k E → V.atPair W m E' → V.mem k m → V.sub E E'

theorem readChain.next (r : readChain V V.omega B Q D R W (V.succ m) F)
    (a : readUnique V F) (h : risingStock V W)
    (z : readRow V F m Y v e) (l : V.atPair W m E) (b : readLag V E Y e Y' E') :
    ∀ k X u c, readRow V F k X u c → ∃ D, V.atPair W k D ∧ readLag V D X c Y' E' := by
  intro k X u c y
  rcases (V.mem_succ _ _).mp (r.2.1 _ _ _ _ y).1 with j|rfl
  · obtain ⟨d,w,t⟩ := r.2.2 _ _ _ _ _ _ _ _ y z j
    exact ⟨_,w,t.trans b (h _ _ _ _ w l j)⟩
  obtain ⟨rfl,rfl,rfl⟩ := a _ _ _ _ _ _ _ z y
  exact ⟨_,l,b⟩

end IU13B2.Dyadic.InternalTree.Loom
