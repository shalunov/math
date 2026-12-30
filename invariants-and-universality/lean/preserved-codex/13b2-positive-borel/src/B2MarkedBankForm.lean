import B2MarkedBankTrace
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


structure testedSeed (V : ZFCModel.{0}) (Q k w Y b z : V.obj) : Prop where
  issued : ∃ X T i I K Z P E F W q, subtreeCarrier V Q T i k w I K Z P E F W q ∧
    sharedRank V Q T w ∧ omegaRosterClosed V T ∧ seedReading V i I E ∧
    seedReading V i P F ∧ V.sub I (V.app i K) ∧ returnSlice V X Q k w T i I K E F W q ∧
    V.atPair (V.app i Y) b z

theorem testedOffer.seed (s₁ : testedOffer V X V.omega Q k w Y b z)
    (c : chartLists V X) (t : chartLists V Q) (q : V.mem Q X)
    (o : omegaRosterClosed V X) : testedSeed V Q k w Y b z := by
  obtain ⟨T,m,tt,s',c',i,_,h,fix,⟨z,e,p⟩,I,_,K,_,Z,_,P,_,E,_,F,_,W,_,l,_,st,
    cls,sp,u,y,r,⟨Y₁,act,hit⟩,D,g,b₀⟩ := s₁
  have a := h.sound c q m
  rw [← map_at a.1 g] at b₀
  rw [← map_at a.1 e] at p
  have arm : subtreeCarrier V Q T i k w I K Z P E F W l :=
    ⟨st.read t,cls,t.trans,tt,a,(subtreeRead.iff a.1).mp sp,fun _ x => map_at a.1 (fix _ x),p⟩
  exact ⟨X,T,i,I,K,Z,P,E,F,W,l,arm,s',o.part c.trans m c',y,r,b₀,u,by rwa [map_at a.1 act]⟩


theorem testedSeed.form (s₁ : testedSeed V Q k w Y Z₁ Z₂) (iy : V.mem Y A)
    (a : Inaccessible V η) (v : levels V η H) (eq : A = V.app H η)
    (b : Inaccessible V σ) (l : levels V σ H') (x : X = V.app H' σ)
    (m : V.mem k η) (z : V.mem w σ) (t : V.mem A Q) (t' : V.mem A X)
    (g : scaleCodes V Q) (g₁ : hasDiagonal V Q) :
    ∃ s : returnData V, ∃ T i W p, s.formed Q A X k w T i W p ∧ sharedRank V Q T w ∧
      V.atPair (V.app s.f Y) Z₁ Z₂ := by
  subst A X
  obtain ⟨⟨_,T,i,I,K,Z,P,E,F,W,q,c,rank,ct,re,rf,cov,r,hit⟩⟩ := s₁
  obtain ⟨B,f,L,p,d,cb⟩ := r.fixedCut c ct a v m t
  obtain ⟨_,u,y⟩ := c.owns.raise v a (c.trans _ t) m l b z
  have br := d.bridge c a v rfl m u y re rf cov
  have base : lowCopy V (V.app H η) B f k w I K Z P E F L p :=
    ⟨c.owns.less,ord_mem b.1.1 z,c.owns.labels,c.owns.tuples,br,d.classes,d.fixes,d.jump,d.span⟩
  refine ⟨⟨B,f,I,K,Z,P,E,F,L,p⟩,T,i,W,q,⟨⟨c,d⟩,ct,cb,base,base.mounted a v rfl c.owns g g₁ t,t'⟩,rank,?_⟩
  change V.atPair (V.app f Y) Z₁ Z₂
  rwa [d.restriction _ iy]

end IU13B2.Dyadic.InternalTree.Loom
