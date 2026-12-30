import B2RosterCopyRow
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


variable {g₀ g₁ g₂ C C' P' p' h₀ h₁ N₁ N₂ E₀ F₀ S₀ : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)


include c₀ in
theorem fiberModel.smallBase (g : omegaRosterClosed V B) : chartSmall V B := by
  have b : chartBase V A := c₀.first.symm ▸ chartBase.rank c₀.low c₀.col
  exact g.small (b.lists c₀.base.source c₀.base.target c₀.base.arrow)

include c₀ in
theorem fiberModel.largeClosed (b : returnCut V A k ℓ j I K E F W p B f L q)
    (ax : V.mem A X) (r : fiberConstants V X T K p j) (g : omegaRosterClosed V B) :
    omegaRosterClosed V T := by
  have c := c₀.smallBase g
  have bt : V.mem B T := by rw [b.image]; exact (r.1.2 _ ax).1
  obtain ⟨R,t⟩ := V.relate B B (V.env B) (fun s => s 0 = s 1) (by sets16410)
  change V.Rel B B R (fun x y => x = y) at t
  obtain ⟨u,m,w⟩ := select t (fun _ n => ⟨_,n,rfl⟩)
  intro y ym
  have cover : supportedGraph V X V.omega j y u B B := by
    intro x n
    obtain ⟨a,D,v,h,va,eq⟩ := c₀.pull (ym.2 _ n).1
    have ab := c₀.lowLabel _ h.label
    have e := (m.2 _ ab).2
    rw [← w _ ab] at e
    have y₁ := (ym.2 _ n).2
    rw [← eq] at y₁
    exact ⟨_,ab,_,ab,e,_,c₀.reads b ax r h va y₁⟩
  obtain ⟨_,s,_,_,sm,gm,_,l⟩ := cover.pickRows m
  exact supportedGraph.combine (c₀.elementary r) c₀.later c₀.high c₀.second c₀.target
    (V.refl_bound _) V.omega_ord.1 ⟨_,V.laws.infinity.1.1⟩ ym gm sm
    (c₀.target _ bt _ (g _ sm)) l

end IU13B2.Dyadic.InternalTree.Loom
