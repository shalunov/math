import B2OwnStepWidth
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


-- The size, cofinality and fixed point arguments of SpanBound at an issued width.
theorem widthArrow.traceSize
    (a : widthArrow V X T i κ ℓ I K E F W q)
    (u : V.sub I (V.app i K)) (k : V.mem K X) (d : V.mem β X)
    (r : V.Product K β R) (t : V.Product (V.power R) I U) :
    V.AtMost (V.app i β) U := by
  obtain ⟨D,d₁⟩ := V.relate (V.app i β) U (push K (push I (push β (V.env i))))
    (fun s => rowCode V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold rowCode singleRow; sets16410)
  change V.Rel (V.app i β) U D (rowCode V K I β i) at d₁
  obtain ⟨f,m,z⟩ := select d₁ (fun _ v => a.traceOf u k d r t v)
  refine ⟨f,m,?_⟩
  intro x y b c eq
  have f₀ := z _ b
  rw [eq] at f₀
  exact rowCode.unique a.arrow a.trans a.target u k d b f₀ (z _ c)

theorem widthArrow.bounds
    (a : widthArrow V X T i κ ℓ I K E F W q)
    (u : V.sub I (V.app i K)) (k : V.mem K X) (d : V.mem δ X)
    (h : V.Cofinality δ δ) (sm : IU13B1.Large.Small V δ K)
    (y₀ : V.mem y (V.app i δ)) :
    ∃ β, V.mem β δ ∧ V.mem y (V.app i β) := by
  obtain ⟨g,s,m,b,w⟩ := a.point u k (a.target _ (a.arrow.1.2 _ d).1 _ y₀)
  obtain ⟨β,t,r⟩ := singleRow.bounded h sm g
  have law : relativeTicket V (fun _ z => ∀ s, V.mem s (z 0) → ∀ y, V.mem y (z 1) →
      singleRow V (z 2) s y → V.mem y (z 3)) := by
    repeat' first | apply relativeTicket.inside | apply relativeTicket.imp |
      apply singleRow.ticket | apply relativeTicket.mem
  exact ⟨_,t,((innerEmbedding.ofFull a.arrow a.trans a.target).read law
    (push K (push δ (push g (V.env β)))) (by
      rintro (_|_|_|n)
      · exact k
      · exact d
      · exact m
      exact a.trans _ d _ t)).mp r s (u _ b) y y₀ w⟩

theorem widthArrow.keepsBySpan
    (a : widthArrow V X T i κ ℓ I K E F W q)
    (u : V.sub I (V.app i K)) (k : V.mem K X)
    (h : Inaccessible V δ) (v : levels V δ L) (l : V.mem ℓ δ) (z : V.mem δ X) :
    V.app i δ = δ ∧ ∀ x, V.mem x δ → V.mem (V.app i x) δ := by
  have km := tuplesLow v h (h.1.1.1 _ l _ a.less) (fun _ e => (a.tuples _).mp e)
  have im : V.mem I (V.app L δ) := by
    apply tuplesLow v h l
    intro x w
    obtain ⟨n,e,m⟩ := ((a.labels _).mp w).1
    exact ⟨_,e,m.map⟩
  have low : ∀ x, V.mem x δ → V.mem (V.app i x) δ := by
    intro β b
    have y := a.trans _ z _ b
    have o := a.arrow.map_ordinal a.target y (ord_mem h.1.1 b)
    obtain ⟨R,r⟩ := V.cartesian K β
    obtain ⟨U,t⟩ := V.cartesian (V.power R) I
    have m := column_product h v km (v.ordinals h.1.1 (at_top _ _) _ b) r
    have bound := column_product h v (rank_power_mem h v m) im t
    obtain ⟨α,hα,s⟩ := rank_member_small h v bound
    exact ordinal_in_actual_rank h.1.1 v (at_top _ _) o
      (rank_mem_of_small_transitive h v ⟨α,hα,ZFCModel.trans (a.traceSize u k y r t) s⟩ o.1)
  refine ⟨V.laws.ext _ _ (fun x => ⟨?_,a.arrow.ordinal_sub_image a.trans a.target z h.1.1 x⟩),low⟩
  intro hit
  obtain ⟨β,t₁,t₂⟩ := a.bounds u k z h.2.2.1 (rank_member_small h v km) hit
  exact h.1.1.1 _ (low _ t₁) _ t₂

end IU13B2.Dyadic.InternalTree.Loom
