import B2OwnTruthRelation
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
theorem ownedQuotient.closed (nw : V.mem n V.omega) (u : codes V n X U)
    (v : codes V n T U') (r : foldLeast V n X T U U' F)
    (h : ownedRelation V A S₀ n X T U p F R) : IU13B1.Large.Closed V n X T U U' R := by
  have c := r.algebra u v
  constructor
  · intro i j' a b D E l
    exact (h _ _).mpr ⟨c.atoms _ _ a b _ _ l,q₀.atoms v a b l⟩
  · intro D E l P Q y z
    obtain ⟨a,b⟩ := (h _ _).mp l
    exact (h _ _).mpr ⟨c.neg _ _ a _ _ y z,q₀.neg nw u v ((r _ _).mp a).2.2 b y z⟩
  · intro D E P Q l m L' R' y z
    obtain ⟨a,b⟩ := (h _ _).mp l
    obtain ⟨a',b'⟩ := (h _ _).mp m
    exact (h _ _).mpr ⟨c.conj _ _ _ _ a a' _ _ y z,
      q₀.conj nw u v ((r _ _).mp a).2.2 ((r _ _).mp a').2.2 b b' y z⟩
  intro i iw D E l P Q y z
  obtain ⟨a,b⟩ := (h _ _).mp l
  exact (h _ _).mpr ⟨c.some _ iw _ _ a _ _ y z,
    q₀.existential nw u v ((r _ _).mp a).2.2 iw b y z⟩

include q₀ in
theorem ownedQuotient.elementary (d : fiberConstants V X T S₀.K p i) :
    Elementary V X T i := by
  refine ⟨d.1,q₀.injective d,?_⟩
  intro n nw U U' u v Y Y' test s t a b z
  obtain ⟨F,r⟩ := pairedRelation.graph u v
  obtain ⟨R,w⟩ := q₀.relation nw u v r
  have read := ((w _ _).mp (test _ (q₀.closed nw u v r w))).2
  have l := q₀.emptyIndex
  have sx := q₀.chart.tuple nw ((u _).mp a)
  obtain ⟨g,gx,m,e⟩ := q₀.constant l.dom sx
  have gm : V.Map g S₀.K U := ⟨m.1,fun _ t => ⟨by rwa [e _ t],(m.2 _ t).2⟩⟩
  have inst : ownedTuple V n X T U p V.empty S₀.K g t := by
    refine ⟨gx,gm,(v _).mp b,?_⟩
    intro j iw
    have y := (((u _).mp a).2 _ iw).1
    obtain ⟨h,m',f,eq⟩ := d.2 _ y
    exact ⟨_,q₀.constantOwned l.dom y m' f,⟨m',fun _ x => by rw [f _ x,e _ x]⟩,
      eq.trans (z _ iw).symm⟩
  refine Iff.trans ?_ (read _ _ _ _ l inst)
  constructor
  · intro x
    refine ⟨S₀.K,fun _ h => h,l.hit,?_⟩
    intro j t'
    exact ⟨fun _ => by change V.mem (V.app g j) Y; rwa [e _ t'],fun _ => t'⟩
  intro h
  obtain ⟨j,t',y⟩ := q₀.extract h
  exact e _ t' ▸ y

end IU13B2.Dyadic.InternalTree.Loom
