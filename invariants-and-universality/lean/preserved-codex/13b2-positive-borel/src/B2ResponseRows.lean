import B2ResponseClass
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

variable {A₀ B₀ : V.obj}

theorem playRow.restrict (r : playRow V K A B i b U D T)
    (h : fullBox V K A₀ B₀) (a : V.sub A₀ A) :
    ∃ R, V.mem R (V.power B₀) ∧ rankTape V V.omega V.empty K A₀ i b R ∧
      ∀ c z, V.mem c K → V.mem z A₀ → (V.atPair R c z ↔ V.atPair T c z) := by
  obtain ⟨R,p⟩ := V.relate K A₀ (V.env T)
    (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
  obtain ⟨H,l,rfl⟩ := r.localRank
  obtain ⟨_,f⟩ := l.1
  obtain ⟨E,e⟩ := r.truth
  refine ⟨R,(V.laws.power_spec _ _).mpr ?_,
    ⟨H,_,E,D,(levels_code r.height).mpr l,(f.2 _ (at_top _ _)).2,e,
    fun c k z y => (p.2 _ _ k y).trans (r.reads _ _ k (a _ y))⟩,p.2⟩
  intro x q
  obtain ⟨c,z,m,n,rfl⟩ := p.1 _ q
  exact h.pair m n

theorem replyBound.lower (p : replyBound V K A₀ γ B₀ b)
    (r : playRow V K A B i (plusThree V i) U D T)
    (a : V.sub A₀ A) (h : levels V γ H) (o : V.Ordinal i) (g : V.mem γ i) :
    ∃ j R U' D', V.mem j b ∧ V.Ordinal j ∧ V.mem γ j ∧
      firstTypeLevel V (replyType V) (playEnv V K A₀ γ) R j ∧
      playRow V K A₀ (V.app H γ) j (plusThree V j) U' D' R ∧
      ∀ c z, V.mem c K → V.mem z A₀ → (V.atPair R c z ↔ V.atPair T c z) := by
  obtain ⟨R,r₀,e,v⟩ := r.restrict p.1 a
  obtain ⟨j,jb,y⟩ := p.2.2 R r₀ ⟨i,o,g,_,_,_,rfl,rfl,rfl,e⟩
  obtain ⟨q,m,_,_,_,rfl,rfl,rfl,x⟩ := y.1
  obtain ⟨U',D',s⟩ := rankTape.frame (K := K) (A := A₀) x
    (plusThree.ordinal q) (plusThree.above q) h m
  exact ⟨j,R,U',D',jb,q,m,y,s,v⟩


end IU13B2.Dyadic.InternalTree.Loom
