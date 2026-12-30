import B2WidthReadings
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


def widthSystem (V : ZFCModel.{0}) (Q k ℓ : V.obj) :=
  ∃ T i I K Z R E F W q, subtreeCarrier V Q T i k ℓ I K Z R E F W q ∧
    omegaRosterClosed V T ∧ seedReading V i I E ∧ seedReading V i R F ∧ V.sub I (V.app i K) ∧
    ∀ η H, Inaccessible V η → levels V η H → V.mem k η → V.mem (V.app H η) Q →
      ∃ B f L g, returnCut V (V.app H η) k ℓ i I K E F W q B f L g ∧ omegaRosterClosed V B

theorem widthOffer.system (u : widthOffer V X V.omega Q k ℓ P)
    (o : V.mem V.omega k) (b : V.Ordinal k) (h : innerGround V A)
    (t : chartLists V Q) (p : ∀ B f, V.atPair P B f → innerEmbedding V A B f) (cx : omegaRosterClosed V X) (tx : V.isTrans X) :
    widthSystem V Q k ℓ := by
  obtain ⟨B,f,r,T,mt,cc,i,_,s,I,_,K,_,Z,_,R,_,E,_,F,_,W,_,q,_,stock,cls,sp,both,
    re,rf,D,d,cover⟩ := u
  have v := stock.read t
  have a := s.full (p _ _ r) h o b v.crit
  rw [← map_at a.1 d] at cover
  obtain ⟨_,m,_,l⟩ := s.2.2.2.2.2
  have c : subtreeCarrier V Q T i k ℓ I K Z R E F W q :=
    ⟨v,cls,t.trans,s.2.1,a,(subtreeRead.iff a.1).mp sp,
      fun _ w => map_at a.1 (s.2.2.2.2.1 _ w),by rwa [map_at a.1 m]⟩
  have ct := cx.part tx mt cc
  refine ⟨_,_,_,_,_,_,_,_,_,_,c,ct,re,rf,cover,?_⟩
  intro η H hu levels' kη y
  have low := tuplesLow levels' hu kη (fun x => (v.tuples x).mp)
  have tr := levels'.trans hu.1.1 (at_top _ _)
  have ky := levels'.ordinals hu.1.1 (at_top _ _) _ kη
  obtain ⟨U,_,g,_,L,_,z,_,e,rc,str,inc,rd⟩ :=
    both _ y tr ky low (returnClosed.rank hu levels' low _)
  have act : ∀ x, V.mem x (V.app H η) → V.app g x = V.app i x := fun _ z =>
    (map_at a.1 (e.2.2.2.1 _ _ (e.2.2.1.2 _ z).2)).symm
  obtain ⟨g',el,ef⟩ := fixedRestrict a c.trans c.target y
  rw [map_at a.1 e.1] at el
  have ee : Elementary V (V.app H η) U g :=
    V.map_ext el.1 e.2.2.1 (fun _ i' => (ef _ i').trans (act _ i').symm) ▸ el
  refine ⟨_,_,_,_,⟨tr,e.2.1,ee,(map_at a.1 e.1).symm,act,
    fun _ w => map_at ee.1 (e.2.2.2.2.1 _ w),
    by rw [act _ ky]; exact c.jump,(subtreeRead.iff ee.1).mp str,rc,inc,?_⟩,?_⟩
  · exact fun _ s' => (map_at cls.map (rd _ _ (rc.map.2 _ s').2)).symm
  rw [← map_at a.1 e.1]
  have om := rank_omega_mem hu levels'
  have ωq := c.trans _ y _ om
  apply ct.part c.target (a.1.2 _ y).1
  apply (widthClosed.image a c.trans c.target ωq y).mp
  exact fun _ f₀ mf => returnClosed.rank hu levels' om _ _ ωq (fun _ z => z) _ f₀ mf

end IU13B2.Dyadic.InternalTree.Loom
