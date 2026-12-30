import B2WidthAttempt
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


def omegaRosterClosed (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ z, V.Map z V.omega X → V.mem z X

theorem widthClosed.image (a : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (w : V.mem V.omega X) (u : V.mem A X) :
    widthClosed V X V.omega A ↔ widthClosed V Y V.omega (V.app j A) := by
  have v : widthClosed V X V.omega A ↔ widthClosed V Y (V.app j V.omega) (V.app j A) :=
    (innerEmbedding.ofFull a tx ty).read (widthClosed.ticket V 0 1) (push V.omega (V.env A))
      (by rintro (_|n); exact w; exact u)
  rwa [(actual_selected_omega_fixed a tx ty w).1] at v

theorem omegaRosterClosed.part (c : omegaRosterClosed V X) (t : V.isTrans X)
    (y : V.mem Y X) (z : widthClosed V X V.omega Y) : omegaRosterClosed V Y :=
  fun _ g => z _ (c _ (fixedMapUp (t _ y) g)) g

def guardedSystem (V : ZFCModel.{0}) (Q k ℓ : V.obj) :=
  ∃ T i I K Z R E F W q, subtreeCarrier V Q T i k ℓ I K Z R E F W q ∧
    omegaRosterClosed V T ∧
    ∀ η H, Inaccessible V η → levels V η H → V.mem k η → V.mem (V.app H η) Q →
      ∃ B f L g, returnCut V (V.app H η) k ℓ i I K E F W q B f L g ∧ omegaRosterClosed V B

theorem guardedAttempt.finish (u : guardedAttempt V X V.omega Q k ℓ P)
    (o : V.mem V.omega k) (b : V.Ordinal k)
    (h : innerGround V A) (t : chartLists V Q)
    (p : ∀ B f, V.atPair P B f → innerEmbedding V A B f) (cx : omegaRosterClosed V X) (tx : V.isTrans X) :
    guardedSystem V Q k ℓ := by
  obtain ⟨B,f,r,T,mt,i,_,s,I,_,K,_,Z,_,R,_,E,_,F,_,W,_,q,_,stock,cls,sp,both,close⟩ := u
  have v := stock.read t
  have a := s.full (p _ _ r) h o b v.crit
  obtain ⟨d,m,_,l⟩ := s.2.2.2.2.2
  have carrier : subtreeCarrier V Q T i k ℓ I K Z R E F W q := ⟨v,cls,t.trans,s.2.1,a,(subtreeRead.iff a.1).mp sp,
    fun _ w => map_at a.1 (s.2.2.2.2.1 _ w),by rwa [map_at a.1 m]⟩
  have ct := cx.part tx mt close
  refine ⟨_,_,_,_,_,_,_,_,_,_,carrier,ct,?_⟩
  intro η H h₁ v₁ k₁ m
  have low := tuplesLow v₁ h₁ k₁ (fun z => (carrier.owns.tuples z).mp)
  have tr := v₁.trans h₁.1.1 (at_top _ _)
  have km := v₁.ordinals h₁.1.1 (at_top _ _) _ k₁
  obtain ⟨B',_,f',_,L,_,g,_,e,b',s',l',r'⟩ := both _ m tr km low (returnClosed.rank h₁ v₁ low _)
  have y := (map_at a.1 e.1).symm
  have act : ∀ x, V.mem x (V.app H η) → V.app f' x = V.app i x := by
    intro x z
    exact (map_at a.1 (e.2.2.2.1 _ _ (e.2.2.1.2 _ z).2)).symm
  obtain ⟨i',d',w⟩ := fixedRestrict a t.trans carrier.target m
  rw [← y] at d'
  have el : Elementary V (V.app H η) B' f' :=
    (V.map_ext d'.1 e.2.2.1 (fun _ z => (w _ z).trans (act _ z).symm)) ▸ d'
  refine ⟨_,_,_,_,⟨tr,e.2.1,el,y,act,fun _ z => map_at el.1 (e.2.2.2.2.1 _ z),
    by rw [act _ km]; exact carrier.jump,(subtreeRead.iff el.1).mp s',b',l',?_⟩,?_⟩
  · intro z u
    exact (map_at carrier.classes.map (r' _ _ (b'.map.2 _ u).2)).symm
  rw [y]
  have om := rank_omega_mem h₁ v₁
  have ωq := t.trans _ m _ om
  apply ct.part carrier.target (a.1.2 _ m).1
  apply (widthClosed.image a t.trans carrier.target ωq m).mp
  exact fun _ _ mf => returnClosed.rank h₁ v₁ om _ _ ωq (fun _ z => z) _ (by assumption) mf

end IU13B2.Dyadic.InternalTree.Loom
