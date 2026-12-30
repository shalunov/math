import B2PairedRows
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

def plusThree (V : ZFCModel.{0}) (i : V.obj) := V.succ (V.succ (V.succ i))

theorem plusThree.ordinal (o : V.Ordinal i) : V.Ordinal (plusThree V i) :=
  ordinal_succ_native (ordinal_succ_native (ordinal_succ_native o))

theorem plusThree.above (_o : V.Ordinal i) : V.mem i (plusThree V i) :=
  (V.mem_succ _ _).mpr (.inl ((V.mem_succ _ _).mpr (.inl (at_top _ _))))

theorem localPlayPair.heights (r : localPlayPair V (playEnv V K A γ) j i)
    (h : levels V γ H) :
    V.Ordinal j ∧ V.Ordinal i ∧ V.mem γ j ∧ V.mem j i ∧ V.mem (plusThree V j) i ∧
      ∃ b b', playCap V j b ∧ playCap V i b' ∧
        playRows V K A (V.app H γ) j i b b' ∧
        playRows V K A (V.app H γ) j i (V.succ j) (V.succ i) ∧
        playRows V K A (V.app H γ) j i (plusThree V j) (plusThree V i) := by
  obtain ⟨ji,⟨y,yp,yi⟩,T,u,v⟩ := r
  obtain ⟨oj,gj,b,_,_,_,T₀,T₁,T₃,_,p,rfl,rfl,rfl,rfl,rfl,l₀,l₁,l₃⟩ := u
  obtain ⟨oi,gi,b',_,_,_,R₀,R₁,R₃,_,p',rfl,rfl,rfl,rfl,w,r₀,r₁,r₃⟩ := v
  obtain ⟨rfl,e⟩ := ordered_inj w
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  have sy : V.mem (plusThree V j) y := yp.succ (yp.succ (yp.succ yp.2.1))
  refine ⟨oj,oi,gj,ji,?_,b,b',p,p',
    playRows.build h l₀ p.1 p.2.1 r₀ p'.1 p'.2.1 gj gi,
    playRows.build h l₁ (ordinal_succ_native oj) (at_top _ _)
      r₁ (ordinal_succ_native oi) (at_top _ _) gj gi,
    playRows.build h l₃ (plusThree.ordinal oj) (plusThree.above oj)
      r₃ (plusThree.ordinal oi) (plusThree.above oi) gj gi⟩
  rcases (V.mem_succ _ _).mp yi with l|rfl
  · exact oi.1 _ l _ sy
  exact sy


end IU13B2.Dyadic.InternalTree.Loom
