import B2OwnedSlice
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


/-- A literal earlier slice read on its own powers. The embedding and
its cut share their quotient tables, with no ambient power added. -/
structure ownedIssuer (V : ZFCModel.{0}) (T Q A k w : V.obj) (d : returnData V) : Prop where
  stock : V.mem d.K A
  cover : V.sub d.I (V.app d.f d.K)
  inner : V.mem A Q
  placed : V.mem d.B T ∧ V.mem d.f T ∧ V.mem w T ∧ V.mem d.I T
  seed : ∃ U i W q, d.edge Q A k w U i W q ∧ sharedRank V Q U w ∧
    omegaRosterClosed V U ∧ seedReading V i d.I d.E ∧ seedReading V i d.P d.F

theorem testedOffer.issue
    (offer : testedOffer V X V.omega Q k w Y b z)
    (c : chartLists V X) (t : chartLists V Q) (q : V.mem Q X)
    (o : omegaRosterClosed V X)
    (sup : V.sub X T) (closed : ownedClosure V T δ V.omega)
    (ed : V.mem η δ) (guard : widthGuard V T V.omega η)
    (m : V.mem k η) (a : V.mem A Q) (e : stageLevel V T η A)
    (y₀ : V.mem Y A) (d : V.mem η T) (tr : V.isTrans T) (ord : V.Ordinal η) :
    ∃ S : returnData V, ownedIssuer V T Q A k w S ∧ V.atPair (V.app S.f Y) b z := by
  obtain ⟨U,u,tu,s',c',i,_,h,fix,⟨z₁,v,p⟩,I,ix,K,kx,Z,_,P,_,E,_,F,_,W,_,l,_,st,
    cls,sp,r,y,rf,⟨Y₁,act,hit⟩,D,g,b₀⟩ := offer
  have ar := h.sound c q u
  rw [← map_at ar.1 g] at b₀
  rw [← map_at ar.1 v] at p
  have arm : subtreeCarrier V Q U i k w I K Z P E F W l :=
    ⟨st.read t,cls,t.trans,tu,ar,(subtreeRead.iff ar.1).mp sp,fun _ x => map_at ar.1 (fix _ x),p⟩
  obtain ⟨ta,cl,words⟩ := closed _ ed guard _ (sup _ (c.trans _ q _ a)) e
  have ka := words _ m K (sup _ kx) (fun x j => (arm.owns.tuples x).mp j)
  obtain ⟨B,f,L,p,mb,mf,_,_,cut⟩ := r.owned arm a ta (e.ordinalSub ord tr d _ m) ka
    ((cl _ ka).smaller sup)
  have cov : V.sub I (V.app f K) := by rwa [cut.restriction _ ka]
  have wm := sup _ (c.trans _ q _ arm.owns.width)
  refine ⟨⟨B,f,I,K,Z,P,E,F,L,p⟩,⟨ka,cov,a,⟨sup _ mb,sup _ mf,wm,sup _ ix⟩,
    U,i,W,l,⟨arm,cut⟩,s',o.part c.trans u c',y,rf⟩,?_⟩
  change V.atPair (V.app f Y) b z
  rwa [cut.restriction _ y₀,map_at ar.1 act]

end IU13B2.Dyadic.InternalTree.Loom
