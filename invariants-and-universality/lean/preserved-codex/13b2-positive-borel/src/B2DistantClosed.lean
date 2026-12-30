import B2DistantRows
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


theorem chartLists.spanClosed (h : chartLists V X) (cl : omegaRosterClosed V X)
    (e : Elementary V X T j) (ty : V.isTrans T) (span : NominalSpan V X T j I)
    (ib : V.sub I B) (eb : V.mem V.empty B)
    (bt : V.mem B T) (sm : omegaRosterClosed V B) : omegaRosterClosed V T := by
  obtain ⟨R,t⟩ := V.relate B B (V.env B) (fun s => s 0 = s 1) (by sets16410)
  change V.Rel B B R (fun x y => x = y) at t
  obtain ⟨u,m,w⟩ := select t (fun _ n => ⟨_,n,rfl⟩)
  intro y ym
  have cov := h.coverOmega cl e ty span ib eb ym m (fun x t => (w _ t).symm)
  obtain ⟨_,s,_,_,ms,mg,_,l⟩ := cov.pickRows m
  exact h.combineOmega cl e ty ym mg ms (ty _ bt _ (sm _ ms)) l

variable {D₀ : returnData V}
theorem returnData.edge.countable (e : D₀.edge X A k w T j L q)
    (h : chartLists V X) (cl : omegaRosterClosed V X) (ax : V.mem A X)
    (bridge : seedBridge V A D₀.B D₀.f D₀.I D₀.K D₀.Z D₀.P D₀.E D₀.F)
    (sm : omegaRosterClosed V D₀.B) (o : V.mem V.omega A) : omegaRosterClosed V T := by
  have eb := (actual_selected_omega_fixed bridge.arrow bridge.source bridge.target o).1
  have bt : V.mem D₀.B T := by rw [e.2.image]; exact (e.1.arrow.1.2 _ ax).1
  exact h.spanClosed cl e.1.arrow e.1.target e.1.span
    (fun _ k => bridge.target _ (bridge.arrow.1.2 _ bridge.small).1 _ (bridge.cover _ k))
    (bridge.target _ (eb ▸ (bridge.arrow.1.2 _ o).1) _ V.laws.infinity.1.1) bt sm

end IU13B2.Dyadic.InternalTree.Loom
