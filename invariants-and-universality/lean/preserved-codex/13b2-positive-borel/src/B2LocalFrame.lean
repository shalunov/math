import B2LocalLeast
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

variable {G : SharpEMDecoder V}

structure playRow (V : ZFCModel.{0}) (K A B i b U D T : V.obj) : Prop where
  height : V.Ordinal b
  localRank : ∃ H, levels V b H ∧ U = V.app H b
  contains : V.sub B U
  point : V.mem i U
  truth : ∃ E, sharpEMTicketFrame V V.empty U K E D
  reads : ∀ c z, V.mem c K → V.mem z A →
    (V.atPair T c z ↔ playTrial V V.omega V.empty U D i c z)

theorem rankTape.frame (p : rankTape V V.omega V.empty K A i b T)
    (o : V.Ordinal b) (m : V.mem i b) (h : levels V γ H) (u : V.mem γ i) :
    ∃ U D, playRow V K A (V.app H γ) i b U D T := by
  obtain ⟨R,U,E,D,l,w,q,r⟩ := p
  have y := (levels_code o).mp l
  obtain ⟨_,f⟩ := y.1
  obtain rfl := map_at f w
  have g := o.1 _ m _ u
  refine ⟨_,D,o,⟨R,y,rfl⟩,?_,y.ordinals o (at_top _ _) _ m,⟨E,q⟩,fun c z k a => r c k z a⟩
  rw [← y.agree h o (below_top g) (at_top _ _)]
  exact y.mono o (at_top _ _) g

theorem playRow.expose (r : playRow V K A B i b U D T)
    (k : V.mem c K) (a : V.mem z A) (m : V.Map z V.omega B) :
    ∃ f, V.Map f V.omega U ∧ sharpAssignmentPush V z f i ∧
      (V.atPair T c z ↔ V.atPair D c f) := by
  have q : V.Map z V.omega U :=
    ⟨m.1,fun _ h => ⟨r.contains _ (m.2 _ h).1,(m.2 _ h).2⟩⟩
  obtain ⟨f,l,v⟩ := sharp_assignment_push_exists r.point q
  exact ⟨f,l,v,(r.reads _ _ k a).trans (playTrial.read q l v)⟩


end IU13B2.Dyadic.InternalTree.Loom
