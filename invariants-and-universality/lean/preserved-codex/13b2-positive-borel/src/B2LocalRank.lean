import B2LocalTape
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

def fullBox (V : ZFCModel.{0}) (A B D : V.obj) := V.Rel A B D (fun _ _ => True)

theorem fullBox.make (V : ZFCModel.{0}) (A B : V.obj) : ∃ D, fullBox V A B D := by
  obtain ⟨D,d⟩ := V.relate A B (V.env A) (fun s => s 0 = s 0) (by sets16410)
  exact ⟨D,d.1,fun _ _ x y => ⟨fun _ => trivial,fun _ => (d.2 _ _ x y).mpr rfl⟩⟩

theorem fullBox.pair (h : fullBox V A B D) (a : V.mem x A) (b : V.mem y B) :
    V.mem (V.ordered x y) D := (h.2 _ _ a b).mpr trivial

theorem rankTape.make (G : SharpEMDecoder V) (h : fullBox V G.C A B)
    (o : V.Ordinal b) (i : V.obj) :
    ∃ T, V.mem T (V.power B) ∧ rankTape V V.omega V.empty G.C A i b T := by
  obtain ⟨H,l⟩ := levels.exists_of_ordinal o
  let U := V.app H b
  obtain ⟨E,_,_,D,_,_,u,_⟩ := sharp_actual_em_literal_frame_rows G U V.empty
  obtain ⟨T,t⟩ := V.relate G.C A (push V.omega (push V.empty (push U (push D (V.env i)))))
    (fun s => playTrial V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (by unfold playTrial; sets16410)
  obtain ⟨_,m⟩ := l.1
  refine ⟨T,(V.laws.power_spec _ _).mpr ?_,H,U,E,D,(levels_code o).mpr l,
    (m.2 _ (at_top _ _)).2,u,fun c k z a => t.2 c z k a⟩
  intro x xt
  obtain ⟨c,z,k,a,rfl⟩ := t.1 _ xt
  exact h.pair k a


end IU13B2.Dyadic.InternalTree.Loom
