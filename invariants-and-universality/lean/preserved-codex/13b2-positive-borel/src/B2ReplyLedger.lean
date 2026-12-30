import B2VisibleColumns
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

theorem columnInclusion (ι : Inclusion V N₀) :
    N₀.atPair (ι.j R) (ι.j x) (ι.j y) ↔ V.atPair R x y := by
  change N₀.mem (N₀.ordered _ _) _ ↔ _
  rw [← ι.ordered,ι.mem]
  rfl

def tableState (a : actualAlphabet V δ) (ξ B j K L : V.obj) (y I J U T : a.ext.obj) :=
  visibleColumns a.ext (a.emb.j ξ) y (a.emb.j B) (a.emb.j (V.app a.H δ))
    (a.emb.j (V.succ j)) (a.emb.j K) (a.emb.j L) a.F I J U T

/-- J is the actual response sequence in the extension. Only the graph
    of the old relation Q is consulted at a single move. -/
structure responseLedger (a : actualAlphabet V δ) (d Q : V.obj) (R P I J : a.ext.obj) : Prop where
  run : choiceRun a.ext R a.F P I (a.emb.j d)
  replies : a.ext.Map J a.ext.omega (a.emb.j (V.app a.H δ))
  legal : ∀ n, a.ext.mem n a.ext.omega →
    a.ext.atPair (a.emb.j Q) (a.ext.app a.F (a.ext.app I n)) (a.ext.app J n)
  timed : ∀ n κ p l v N, a.ext.mem n a.ext.omega →
    moveTag a.ext (a.ext.app a.F (a.ext.app I n)) κ p l v N → a.ext.mem l (a.ext.succ n)

theorem responseLedger.old (t : responseLedger a₀ d Q RR PP II JJ)
    (v : a₀.ext.mem nn a₀.ext.omega) :
    ∃ m r, V.mem m (V.app a₀.H δ) ∧ V.mem r (V.app a₀.H δ) ∧
      a₀.emb.j m = a₀.ext.app a₀.F (a₀.ext.app II nn) ∧
      a₀.emb.j r = a₀.ext.app JJ nn ∧ V.atPair Q m r := by
  obtain ⟨m,y,g⟩ := (a₀.emb.members _ _).mp (a₀.table.1.2 _ (t.run.indices.2 _ v).1).1
  obtain ⟨r,x,h⟩ := (a₀.emb.members _ _).mp (t.replies.2 _ v).1
  refine ⟨m,r,y,x,g,h,(columnInclusion a₀.emb).mp ?_⟩
  rw [g,h]
  exact t.legal _ v


end IU13B2.Dyadic.InternalTree.Loom
