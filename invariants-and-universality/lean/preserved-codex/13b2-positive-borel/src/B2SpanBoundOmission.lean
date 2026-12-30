import B2SpanBoundWidth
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


variable {g₀ M₀ h₀ Z₃ : V.obj}
variable {r₀' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H η)}
variable {t' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H σ)}
variable {r' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H ρ)}


/-- The large successor cannot own every subset of the square
of its original support, even when the root extends the small issuer. -/
theorem rootedAction.omission (a : rootedAction r₀' D T i')
    (l : Woodin V δ) (wide : ampleCarrier V δ a₀.H D)
    (e : Inaccessible V η) (ed : V.mem η δ) (ke : V.mem κ η) (el : V.mem η ℓ)
    (p : V.Product r₀'.I r₀'.I P) :
    ∃ U, V.sub U P ∧ ¬ V.mem U T := by
  have v := a₀.levelsOk
  have o := l.1.1.1
  obtain ⟨H₁,v₁⟩ := v.restrict o ed
  have eq := v.agree v₁ o (below_top ed) (at_top _ _)
  have k := v₁.ordinals e.1.1 (at_top _ _) _ ke
  have ku := tuplesLow v₁ e ke (fun x t => (r₀'.edge.tuples _).mp t)
  obtain ⟨M,d⟩ := V.cartesian r₀'.K r₀'.K
  have du := column_product e v₁ ku ku d
  have dv := rank_power_mem e v₁ du
  have inc : V.sub (V.app H₁ η) (V.app a₀.H η) := by rw [eq]; exact fun _ t => t
  obtain ⟨J,u⟩ := V.cartesian η r₀'.I
  have bound := r₀'.pointBound v₁ e ke dv (inc _ dv) u
  have low := V.trans (sub_bound ((ord_mem o r₀'.issuer.ellδ).1 _ el))
    (widthToSeeds r₀'.edge.labels)
  have big := V.trans bound (product_bound u p low (V.refl_bound _))
  obtain ⟨_,_,_,_,_,_,_,_,arr,_,_,_,_,cut⟩ := a
  have sub := arr.trans _ (wide.contains _ (column_level v ed))
  have base : chartBase V (V.app a₀.H η) := eq.symm ▸ chartBase.rank e v₁
  have labels := r₀'.labelImage (inc _ k) base (inc _ ku)
  have cells : V.sub P (V.app r₀'.f M) := by
    intro x t
    obtain ⟨i,y,r,b,rfl⟩ := (p _).mp t
    exact fullRectangle.image r₀'.step r₀'.before r₀'.after (inc _ ku) (inc _ ku)
      (inc _ du) d (labels _ r) (labels _ b)
  rw [cut.restriction _ (inc _ du)] at cells
  rw [cut.restriction _ (inc _ dv)] at big
  by_contra no
  apply targetNoInjection V P
  apply V.trans _ big
  apply sub_bound
  intro U h
  have h₀ := (V.laws.power_spec _ _).mp h
  have q : V.mem U T := Classical.byContradiction (fun m => no ⟨_,h₀,m⟩)
  exact (rankSubsetCell.image arr.arrow arr.trans arr.target
    (sub _ (inc _ du)) (sub _ (inc _ dv)) q).mpr (fun _ g => cells _ (h₀ _ g))

end IU13B2.Dyadic.InternalTree.Loom
