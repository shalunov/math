import B2RegularFoldRealize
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


variable {C C' S₁ : V.obj}

theorem protectedFold.match (fr : protectedFold V X B D Q T j Z p k π N C Y v r c)
    (a : V.isTrans T) (e : Elementary V T B j) (z : V.mem Z T) (tz : V.isTrans Z)
    (eq : V.app j Z = D) (ma : rankMargin V X B D α)
    (d : stageTower V X) (wx : V.mem w X) (m : V.mem k T) (jw : V.app j k = w)
    (w₀ : Inaccessible V w) (w₁ : V.mem w α)
    (ct : V.mem C' X) (hc : stageLevel V X w C')
    (cp : V.app π S₁ = C') (sq : V.mem S₁ Q)
    (pu : V.app p S₁ = V.app u S₁)
    (ag : ∀ x, V.mem x S₁ → V.app p x = V.app u x) :
    C = V.app u S₁ ∧ V.app c C = C' ∧ V.app v S₁ = C ∧
      ∀ x, V.mem x S₁ → V.app v x = V.app u x := by
  subst D
  subst w
  have h := d.unique wx w₀.1.1 fr.high fr.level ct hc
  have h' := fr.image.trans h
  have y := fr.chart.reflect sq fr.member (cp.trans h'.symm)
  have f₀ := fr.descent.descent.chart
  have f₁ := (fr.descent.compress a e z tz m ma w₀ w₁).2.2.1
  refine ⟨?_,h',y,?_⟩
  · exact f₁.symm.trans ((congrArg (V.app r) y.symm).trans ((f₀.commutes _ sq).trans pu))
  intro x hx
  have xq := fr.chart.graph.source _ sq _ hx
  have cm := (fr.chart.graph.arrow.mem_iff xq sq).mpr hx
  rw [y] at cm
  exact (f₀.fixed _ cm).symm.trans ((f₀.commutes _ xq).trans (ag _ hx))

end IU13B2.Dyadic.InternalTree.Loom
