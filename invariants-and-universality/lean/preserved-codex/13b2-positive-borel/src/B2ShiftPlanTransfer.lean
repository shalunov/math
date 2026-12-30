import B2ShiftPlanLaw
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


theorem planLaw.plan (l : planLaw V P T E z G₁ K F A f) (o : V.Ordinal K) :
    openPlan V P T E z G₁ K F A f := by
  obtain ⟨s,u,r,p,a,b,t,d⟩ := l
  refine ⟨s,u,o,r,fun x => ⟨a _,fun w => b _ w.1 w.2⟩,p,?_,?_⟩
  · intro x g
    obtain ⟨m,q⟩ := p.2 _ g
    have i := t _ g _ m q
    have j := (a _ g).1
    have v := d _ j _ (u _ m) i (fun _ => q)
    exact ⟨i,v.2 _ (r.2 _ j).1 _ (r.2 _ m).1 (r.2 _ j).2 (r.2 _ m).2⟩
  intro x y g n k e
  have v := d _ g _ k e (fun q => (n q).elim)
  exact ⟨v.1,v.2 _ (r.2 _ g).1 _ (r.2 _ v.1).1 (r.2 _ g).2 (r.2 _ v.1).2⟩

structure planIn (V : ZFCModel.{0}) (X P T E z G₁ K F A f : V.obj) : Prop where
  plan : openPlan V P T E z G₁ K F A f
  positions : V.mem P X
  turns : V.mem T X
  edges : V.mem E X
  region : V.mem G₁ X
  bound : V.mem K X
  ranks : V.mem F X
  domain : V.mem A X
  policy : V.mem f X

theorem planIn.image (p : planIn V X P T E z G₁ K F A f)
    (e : IU13B1.Large.Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y) :
    planIn V Y (V.app j P) (V.app j T) (V.app j E) (V.app j z) (V.app j G₁)
      (V.app j K) (V.app j F) (V.app j A) (V.app j f) := by
  have m := (innerEmbedding.ofFull e a b).read (planLaw.ticket V)
    (push P (push T (push E (push z (push G₁ (push K (push F (push A (V.env f))))))))) (by
      rintro (_|(_|(_|(_|(_|(_|(_|(_|n))))))))
      · exact p.positions
      · exact p.turns
      · exact p.edges
      · exact a _ p.region _ p.plan.start
      · exact p.region
      · exact p.bound
      · exact p.ranks
      · exact p.domain
      · exact p.policy)
  exact ⟨planLaw.plan (m.mp p.plan.law) (e.map_ordinal b p.bound p.plan.bound),
    (e.1.2 _ p.positions).1,(e.1.2 _ p.turns).1,(e.1.2 _ p.edges).1,
    (e.1.2 _ p.region).1,(e.1.2 _ p.bound).1,(e.1.2 _ p.ranks).1,
    (e.1.2 _ p.domain).1,(e.1.2 _ p.policy).1⟩

end IU13B2.Dyadic.InternalTree.Loom
