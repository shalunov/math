import B2TypeSupply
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

/-- A limit above both bounds, internal even for a nonstandard omega. -/
theorem allLiteralTails.play_limit (t : allLiteralTails V) (a : V.Ordinal γ) :
    ∃ b, V.Ordinal b ∧ V.mem γ b ∧ V.mem V.omega b ∧
      ¬ ∃ e, V.mem e b ∧ b = V.succ e := by
  obtain ⟨J',h⟩ := t V.empty γ a (fun _ x => (V.laws.empty_spec _ x).elim)
  obtain ⟨f,X,m,u,r⟩ := h.blocks V.omega V.omega V.omega_ord V.omega_ord
  obtain ⟨D,v⟩ := V.cut X (IU16410.push V.omega (V.env f))
    (fun s => ∃ n, V.mem n (s 1) ∧ V.atPair (s 2) n (s 0)) (by sets16410)
  change ∀ z, V.mem z D ↔ V.mem z X ∧ ∃ n, V.mem n V.omega ∧ V.atPair f n z at v
  have entry n hn := (v _).mpr ⟨(m.2 n hn).1,n,hn,(m.2 _ hn).2⟩
  have out z (hz : V.mem z D) : ∃ n, V.mem n V.omega ∧ V.app f n = z := by
    obtain ⟨_,n,p,q⟩ := (v z).mp hz
    exact ⟨n,p,map_at m q⟩
  have od : ∀ z, V.mem z D → V.Ordinal z := by
    intro z hz
    obtain ⟨n,p,rfl⟩ := out z hz
    exact (h.ord _ (u n p).1).1
  have z := V.laws.infinity.1.1
  have l := V.laws.union_spec D
  refine ⟨_,union_ordinals_native od,(l _).mpr ⟨_,entry _ z,(h.ord _ (u _ z).1).2⟩,
    (l _).mpr ⟨_,entry _ z,(u _ z).2⟩,?_⟩
  rintro ⟨e,ed,eq⟩
  obtain ⟨b,bd,eb⟩ := (l _).mp ed
  obtain ⟨n,p,rfl⟩ := out b bd
  have q := V.laws.infinity.1.2 _ p
  have y := (l _).mpr ⟨_,entry _ q,r _ _ p q (at_top _ _)⟩
  rw [eq] at y
  rcases (V.mem_succ _ _).mp y with smaller|same
  · exact InternalTree.not_self ((od _ bd).1 _ eb _ smaller)
  · exact InternalTree.not_self (same ▸ eb)


end IU13B2.Dyadic.InternalTree.Loom
