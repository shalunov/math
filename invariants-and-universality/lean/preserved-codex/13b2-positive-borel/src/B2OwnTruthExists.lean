import B2OwnTruthForward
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


variable {S₀ : returnData V} {U' g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


include q₀ in
theorem ownedQuotient.existential
    (nw : V.mem n V.omega) (u : codes V n X U) (v : codes V n T U')
    (pair : pairedRelation V n X T U U' Y Y') (iw : V.mem i n)
    (h : ownedHolds V A S₀ n X T U p Y Y')
    (q : IU13B1.Large.project V n X Y i R) (z : IU13B1.Large.project V n T Y' i R') :
    ownedHolds V A S₀ n X T U p R R' := by
  have next : pairedRelation V n X T U U' R R' := fun _ l => l.some _ iw _ _ (pair _ l) _ _ q z
  intro a D g t d l
  refine ⟨q₀.forward nw u v pair iw h q z d l,?_⟩
  intro y
  obtain ⟨t',b,act⟩ := (z _).mp y
  obtain ⟨s',N,f,m,fx,n',eq⟩ := q₀.pull (act.2.1.2 _ iw).1
  obtain ⟨a',C,r,w,j',r₁,w₁,r',d'⟩ := q₀.joint d m
  obtain ⟨g',x',gm,e⟩ := q₀.update nw u iw l.2.1 l.1 r'.1 d'.1 n' r₁ w₁ j'.dom fx
  have rep : ownedTuple V n X T U p a' C g' t' := by
    refine ⟨x',gm,act.2.1,?_⟩
    intro j jw
    obtain ⟨hj,hx,hv⟩ := q₀.coord nw u j'.dom x' gm jw
    refine ⟨_,hx,hv,?_⟩
    by_cases yes : j = i
    · subst j
      exact (q₀.reindex j' m w₁ d' hx fx hv.1 n' (fun _ x => (hv.2 _ x).trans (e _ x).2)).trans eq
    obtain ⟨h₀,x₀,m₀,w₀⟩ := l.2.2.2 _ jw
    refine (q₀.reindex j' d r₁ r' hx x₀ hv.1 m₀.1 ?_).trans (w₀.trans (act.2.2 _ jw yes))
    intro x a₁
    rw [hv.2 _ a₁,m₀.2 _ (r'.1.2 _ a₁).1]
    exact ((e _ a₁).1.2.2 _ jw yes).symm
  have s := (h _ _ _ _ j' rep).mpr b
  exact q₀.implication nw u v pair next j' d r' r₁ x' l.1 gm l.2.1 s
    (fun _ a b => (q _).mpr ⟨_,b,(e _ a).1⟩)

end IU13B2.Dyadic.InternalTree.Loom
