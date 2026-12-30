import B2OwnStepActual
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



/-- A large arrow using the actual two issued tables. No global table ownership
in the earlier carrier is needed to bound ordinal traces. -/
structure widthArrow (V : ZFCModel.{0}) (X T i κ ℓ I K E F W q : V.obj) : Prop where
  trans : V.isTrans X
  target : V.isTrans T
  arrow : Elementary V X T i
  span : NominalSpan V X T i I
  classes : subtreeQuotient V X T i I K E F W q
  labels : ∀ s, V.mem s I ↔ DistinctFiniteSeed V ℓ s
  tuples : ∀ s, V.mem s K ↔ ∃ n, V.mem n V.omega ∧ V.Map s n κ
  less : V.mem κ ℓ

-- The trace argument of SpanBoundRead and SpanBoundTrace needs only these fields.
theorem widthArrow.point
    (a : widthArrow V X T i κ ℓ I K E F W q)
    (u : V.sub I (V.app i K)) (k : V.mem K X) (h : V.mem y T) :
    ∃ g s, V.mem g X ∧ V.mem s I ∧ singleRow V (V.app i g) s y := by
  rcases a.span _ h with ⟨x,z,rfl⟩|⟨g,s,gx,t,_,hit,one⟩
  · obtain ⟨s,b,g,m,gg,l,_⟩ := a.classes.diagonal _ _ (a.arrow.1.2 _ z).2
    have d : relativeTicket V (fun _ r => ∀ s, V.mem s (r 1) → singleRow V (r 0) s (r 2)) := by
      apply relativeTicket.inside
      apply singleRow.ticket
    have r : ∀ s, V.mem s (V.app i K) → singleRow V (V.app i g) s (V.app i x) :=
      ((innerEmbedding.ofFull a.arrow a.trans a.target).read d (push g (push K (V.env x)))
        (by rintro (_|_|n); exact m; exact k; exact z)).mp (by
          intro s j
          refine ⟨l _ j,?_⟩
          rintro _ _ b rfl
          exact (map_at gg b).symm.trans (map_at gg (l _ j)))
    exact ⟨_,_,m,b,r _ (u _ b)⟩
  refine ⟨_,_,gx,t,hit,?_⟩
  rintro _ _ w rfl
  exact one _ w

theorem widthArrow.traceOf
    (a : widthArrow V X T i κ ℓ I K E F W q)
    (u : V.sub I (V.app i K)) (k : V.mem K X) (d : V.mem β X)
    (r : V.Product K β R) (t : V.Product (V.power R) I U)
    (x : V.mem y (V.app i β)) :
    ∃ b, V.mem b U ∧ rowCode V K I β i y b := by
  obtain ⟨g,s,m,b,w⟩ := a.point u k (a.target _ (a.arrow.1.2 _ d).1 _ x)
  obtain ⟨D,f⟩ := V.cut R (V.env g)
    (fun r => ∃ x y, r 0 = V.ordered x y ∧ singleRow V (r 1) x y) (by unfold singleRow; sets16410)
  change ∀ z, V.mem z D ↔ V.mem z R ∧ ∃ x y, z = V.ordered x y ∧ singleRow V g x y at f
  have t₁ := (V.laws.power_spec _ _).mpr (show V.sub D R from fun _ p => ((f _).mp p).1)
  refine ⟨_,(product_entry t _ _).mpr ⟨t₁,b⟩,g,_,s,D,(a.arrow.1.2 _ m).2,b,w,rfl,?_⟩
  intro x h y j
  constructor
  · intro h'
    obtain ⟨_,k,l,e,z⟩ := (f _).mp h'
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    exact z
  exact fun z => (f _).mpr ⟨(product_entry r _ _).mpr ⟨h,j⟩,_,_,rfl,z⟩

end IU13B2.Dyadic.InternalTree.Loom
