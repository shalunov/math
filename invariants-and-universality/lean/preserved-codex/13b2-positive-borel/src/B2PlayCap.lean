import B2PlayLimit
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

def playCap (V : ZFCModel.{0}) (γ b : V.obj) :=
  V.Ordinal b ∧ V.mem γ b ∧ (¬ ∃ e, V.mem e b ∧ b = V.succ e) ∧
    ∀ z, V.mem z b → V.mem γ z → ∃ e, V.mem e z ∧ z = V.succ e

theorem playCap.make (t : allLiteralTails V) (a : V.Ordinal γ) :
    ∃ b, playCap V γ b := by
  obtain ⟨b,o,g,_,n⟩ := t.play_limit a
  obtain ⟨D,d⟩ := V.cut (V.succ b) (V.env γ)
    (fun s => V.mem (s 1) (s 0) ∧ ¬ ∃ e, V.mem e (s 0) ∧ s 0 = V.succ e) (by sets16410)
  change ∀ z, V.mem z D ↔ V.mem z (V.succ b) ∧ V.mem γ z ∧
    ¬ ∃ e, V.mem e z ∧ z = V.succ e at d
  obtain ⟨r,rd,l⟩ := V.laws.foundation D (nonempty_set ((d b).mpr ⟨at_top _ _,g,n⟩))
  obtain ⟨m,w,k⟩ := (d _).mp rd
  have os := ordinal_succ_native o
  exact ⟨r,ord_mem os m,w,k,fun z zr gz => Classical.byContradiction fun hz =>
    l z zr ((d z).mpr ⟨os.1 _ m _ zr,gz,hz⟩)⟩

theorem playCap.unique (p : playCap V γ b) (q : playCap V γ c) : b = c := by
  rcases ord_trichotomy_native p.1 q.1 with h|h|h
  · exact h
  · exact (p.2.2.1 (q.2.2.2 _ h p.2.1)).elim
  · exact (q.2.2.1 (p.2.2.2 _ h q.2.1)).elim

theorem playCap.succ (p : playCap V γ b) (i : V.mem j b) : V.mem (V.succ j) b := by
  rcases ord_compare (ordinal_succ_native (ord_mem p.1 i)) p.1 with l|l
  · exact (p.2.2.1 ⟨j,i,V.laws.ext _ _ (fun z => ⟨l z,fun h => by
      rcases (V.mem_succ _ _).mp h with u|rfl
      · exact p.1.1 _ i _ u
      · exact i⟩)⟩).elim
  exact l


end IU13B2.Dyadic.InternalTree.Loom
