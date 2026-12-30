import B2ArenaRanks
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

variable {G : SharpEMDecoder V} {A₀ B₀ : V.obj}

theorem arenaRanks.contain (h : arenaRanks G δ X γ H A j i τ W A₀ B₀ b) :
    V.sub (V.app W τ) (V.app H γ) ∧ V.sub A₀ A := by
  have u : V.sub (V.app W τ) (V.app H γ) := by
    rw [← h.large.height.agree h.lower h.large.bound (below_top h.small) (at_top _ _)]
    exact h.large.height.mono h.large.bound (at_top _ _) h.small
  refine ⟨u,fun z p => (h.large.parameters z).mpr ?_⟩
  have m := (h.inputs z).mp p
  exact ⟨m.1,fun _ l => ⟨u _ (m.2 _ l).1,(m.2 _ l).2⟩⟩

theorem arenaRanks.shrink (h : arenaRanks G δ X γ H A j i τ W A₀ B₀ b)
    (r : playRow V G.C A (V.app H γ) j (plusThree V j) U D T) :
    ∃ β R U' D', V.Ordinal β ∧ V.mem τ β ∧ V.mem β b ∧ V.mem (plusThree V β) j ∧
      firstTypeLevel V (replyType V) (playEnv V G.C A₀ τ) R β ∧
      playRow V G.C A₀ (V.app W τ) β (plusThree V β) U' D' R ∧
      ∀ c z, V.mem c G.C → V.mem z A₀ → (V.atPair R c z ↔ V.atPair T c z) := by
  obtain ⟨oj,_,gj,_⟩ := h.large.matching
  obtain ⟨β,R,U',D',m,o,n,t,v,f⟩ := h.bound.lower r h.contain.2 h.lower oj (oj.1 _ gj _ h.small)
  have p : ∀ x, V.mem x γ → V.mem (V.succ x) γ := by
    intro x xg
    rcases ord_compare (ordinal_succ_native (ord_mem h.large.bound xg)) h.large.bound with l|l
    · exact (h.limit ⟨x,xg,V.laws.ext _ _ (fun z => ⟨l z,fun a => by
        rcases (V.mem_succ _ _).mp a with u|rfl
        · exact h.large.bound.1 _ xg _ u
        · exact xg⟩)⟩).elim
    exact l
  exact ⟨β,R,U',D',o,n,m,oj.1 _ gj _ (p _ (p _ (p _ (h.large.bound.1 _ h.cap _ m)))),t,v,f⟩


end IU13B2.Dyadic.InternalTree.Loom
