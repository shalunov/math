import B2CompactWitness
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


theorem lightIn.encode
    (p : playBase G δ (V.ordered X f) τ W A) (l : Inaccessible V δ)
    (s : levels V δ L) (res : lightReserve V D V.empty V.omega (V.app L δ))
    (q₀ : V.mem τ β) (o : V.Ordinal β) (v : levels V (plusThree V β) H)
    (w : ∀ z, V.mem z J ↔ V.Map z V.omega (V.app L ν))
    (t : rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X f ν N β (V.succ β)) :
    lightIn G (V.app H (plusThree V β)) D (V.ordered X f) δ ν β J N := by
  obtain ⟨U,_,_,r,m,_⟩ := rankFragment.values p l s (ordinal_succ_native o) (at_top _ _) q₀ t
  obtain ⟨H₁,h₁,b⟩ := r.localRank
  obtain ⟨_,fr⟩ := r.truth
  obtain ⟨y,z⟩ := threeColumnPower v o
  have ob := plusThree.ordinal o
  have sb : V.mem (V.succ β) (V.succ (plusThree V β)) := below_top (below_top (at_top _ _))
  have ub := b.trans ((v.agree h₁ ob sb (at_top _ _)).symm.trans z)
  have db := o.1 _ q₀ _ p.large
  have small : V.mem δ (V.succ (plusThree V β)) := below_top (below_top (below_top (below_top db)))
  have base : V.sub (V.app L δ) (V.app H β) := by
    rw [← v.agree s ob small (at_top _ _)]
    exact v.mono ob (below_top (below_top (below_top (at_top _ _)))) db
  have a : lightReserve V D V.empty V.omega (V.app H β) :=
    ⟨res.sep,fun _ g => base _ (res.region _ g),res.index,res.payload⟩
  have big : V.sub (V.app L δ) (V.power (V.app H β)) := by
    rw [← z]
    exact fun _ x => v.mono ob sb (at_top _ _) _ (base _ x)
  have codes := s.trans l.1.1 (at_top _ _) _ (column_codes G l s)
  obtain ⟨_,_,_,_,_,_,_,j₁⟩ := sharp_actual_em_literal_frame_rows G U V.empty
  have read := m.changeTruth fr j₁
  have step := j₁.step
  rw [ub] at read step
  obtain ⟨E,T,ee,tt,k,g,d⟩ := a.truth (G:=G) (fun _ x => big _ (codes _ x)) step
  have below : V.sub (V.app L ν) (V.power (V.app H β)) :=
    fun _ x => big _ (s.mono l.1.1 (at_top _ _) t.1 _ x)
  have top : V.mem (V.power (V.app H β)) (V.app H (plusThree V β)) := by
    rw [← z]
    exact column_level v (below_top (at_top _ _))
  rw [y] at top ⊢
  exact ⟨_,top,E,ee,T,tt,twoDown.power V _,big _ (s.ordinals l.1.1 (at_top _ _) _ t.1),
    ub ▸ r.contains _ (p.stages.ordinals (ord_mem o q₀) (at_top _ _) _ p.large),
    ub ▸ r.contains _ p.parameter,ub ▸ r.point,g,lightDisplay.fromReads read below k w d⟩

end IU13B2.Dyadic.InternalTree.Loom
