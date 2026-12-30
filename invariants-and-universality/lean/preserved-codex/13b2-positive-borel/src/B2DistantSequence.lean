import B2ElasticActual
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


theorem chartLists.moved (h : chartLists V X) (b : V.isTrans T) (e : Elementary V X T j) :
    chartLists V T := by
  have w := h.omega
  exact ⟨b,(actual_selected_omega_fixed e h.trans b w).1 ▸ (e.1.2 _ w).1,
    (e.transfer3 (chartInsert.form V) w w w).mp h.insert,h.ranges.down e w⟩

theorem chartLists.readSequence (h : chartLists V X) (m : omegaRosterClosed V X) :
    readsAll V X V.omega f W := by
  intro p
  obtain ⟨P,u⟩ := V.relate V.omega X (push f (V.env W))
    (fun s => rowValue V (s 2) (s 3) (s 0) (s 1)) (by unfold rowValue; sets16410)
  change V.Rel V.omega X P (rowValue V f W) at u
  obtain ⟨g,t,r⟩ := select u p
  have gx := m _ t
  obtain ⟨C,y,c⟩ := h.ranges _ gx
  have mf : V.Map g V.omega C := by
    refine ⟨t.1,?_⟩
    intro x a
    obtain ⟨b,d⟩ := t.2 _ a
    have mx := h.trans _ h.omega _ a
    exact ⟨(c _ b).mpr ⟨_,mx,(graphIn_iff h.trans gx mx b).mpr d⟩,d⟩
  exact ⟨C,y,_,gx,mf,fun _ q => ⟨_,(mf.2 _ q).2,r _ q⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
