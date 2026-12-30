import B2IssuerBookRecord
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


variable {C J₁ O₁ U₁ F₁ ω₁ ζ : V.obj}

def issuerOctet (V : ZFCModel.{0}) (C B N μ ℓ J₁ K η : V.obj) :=
  V.ordered (V.ordered (V.ordered C B) (V.ordered N μ)) (V.ordered (V.ordered ℓ J₁) (V.ordered K η))

theorem issuerOctet.read (h : chartHull V P A T f)
    (m : V.mem (issuerOctet V C B N μ ℓ J₁ K η) A) :
    V.mem C A ∧ V.mem B A ∧ V.mem N A ∧ V.mem μ A ∧ V.mem ℓ A ∧ V.mem J₁ A ∧ V.mem K A ∧ V.mem η A := by
  obtain ⟨l,r⟩ := h.components m
  obtain ⟨i,j⟩ := h.components l
  obtain ⟨u,v⟩ := h.components r
  exact ⟨(h.components i).1,(h.components i).2,(h.components j).1,(h.components j).2,
    (h.components u).1,(h.components u).2,h.components v⟩

theorem internalIssuer.test
    (s : internalIssuer V L W G₁ k m j C B N μ ℓ J₁ K η E)
    (u : V.Map j (V.app L k) (V.app L (V.succ m))) (t : V.isTrans (V.app L k)) :
    issuerTest V V.omega W (V.app L k) (V.app L m) (V.app L (V.succ m)) j k m C B N μ ℓ J₁ K η E := by
  have r := s.record
  have g := (u.2 _ r.early.1).2
  rw [r.image] at g
  exact ⟨issuerCoreGraph.iff.mpr r.core,r.early.1,r.early.2,r.late.1,r.late.2.1,
    r.late.2.2.1,r.late.2.2.2,r.height,r.guard,r.rank,r.bound,r.prior,g,
    fun _ v => ⟨_,(u.2 _ (t _ r.early.1 _ v)).2,r.graph _ v⟩,
    (spanGraph.iff u).mpr r.span,s.height,s.high,s.oldLevel.1,s.oldLevel.2,
    s.newLevel.1,s.newLevel.2,s.support⟩

theorem issuerTest.restore
    (s : issuerTest V V.omega W (V.app L k) (V.app L m) (V.app L (V.succ m)) j k m C B N μ ℓ J₁ K η E)
    (u : V.Map j (V.app L k) (V.app L (V.succ m))) (h : chartHull V P A T f)
    (a : V.mem (issuerOctet V C B N μ ℓ J₁ K η) A) :
    internalIssuer V L W A k m j C B N μ ℓ J₁ K η E := by
  obtain ⟨p,i,i',v,w,z,g,b,c,d,e,l,r,q,t,x,y,y₁,y₂,y₃,y₄,o⟩ := s
  refine ⟨⟨issuerCoreGraph.iff.mp p,issuerOctet.read h a,⟨i,i'⟩,⟨v,w,z,g⟩,b,c,d,e,l,
    map_at u r,?_,(spanGraph.iff u).mp t⟩,x,y,⟨y₁,y₂⟩,⟨y₃,y₄⟩,o⟩
  intro z m
  obtain ⟨_,r₁,r₂⟩ := q _ m
  rwa [map_at u r₁]

end IU13B2.Dyadic.InternalTree.Loom
