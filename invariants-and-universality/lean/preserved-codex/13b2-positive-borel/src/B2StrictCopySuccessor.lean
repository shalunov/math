import B2StrictCopyFootprint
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


variable {s₁ : returnData V} {C C' M₁ M₂ : V.obj}

theorem stagePreparation.successorCopy
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega) (mw : V.mem m V.omega)
    (next : V.succ m = n) (lt : V.atPair I k n) (a : StageArrow V J k n j)
    (u₁ : stageMediator V (V.app Q k) X (V.app D k) u (V.app R k) c)
    (u₂ : stageMediator V (V.app Q m) Y (V.app D m) v₀ (V.app R m) e)
    (l₀ : s₁.base C μ ℓ) (cm : V.mem C X) (cm' : V.mem s₁.B Y) (im : V.mem s₁.I Y)
    (em : V.mem η X) (oη : V.Ordinal η) (we : widthGuard V X V.omega η) (le : stageLevel V X η C)
    (agree : V.app e (V.app s₁.f s₁.K) = V.app j (V.app c s₁.K)) :
    ∃ b A' T' p i' g₁ I₁,
      selectedSupport V X (V.app j (V.app D k)) b s₁.K Y (V.app D m) e s₁.I ℓ ∧
      (∀ z, V.mem z X → V.app b z = V.app j (V.app c z)) ∧
      comparedSpan V X (V.app j (V.app D k)) b s₁.K s₁.I e A' T' p i' g₁ ∧
      (∀ z, V.mem z I₁ ↔ ∃ a, V.mem a s₁.I ∧ z = V.app p (V.app e a)) ∧
      NominalSpan V X T' i' I₁ ∧
      (∀ Z, V.mem Z X → ∃ d, Elementary V Z (V.app i' Z) d ∧
        ∀ z, V.mem z Z → V.app d z = V.app i' z) ∧
      (∀ Z, V.mem Z T' → ∃ d, Elementary V Z (V.app g₁ Z) d ∧
        ∀ z, V.mem z Z → V.app d z = V.app g₁ z) ∧
      (∀ Z p' w, V.mem Z T' → V.app g₁ Z = V.app D (V.succ m) →
        stageChart V (V.app Q n) Z p' →
        (∀ x, V.mem x (V.app Q n) → V.app g₁ (V.app p' x) = V.app (V.app R n) x) →
        V.mem w T' → Inaccessible V (V.app g₁ w) → V.mem (V.app g₁ w) β →
        smallTransfer V T' w Y →
        ∃ C₀ Y' i₀ π₁ c₀, protectedFold V (V.app L n) (V.app j (V.app D k)) (V.app D n)
          (V.app Q n) T' g₁ Z p' w (V.app R n) Y C₀ Y' i₀ π₁ c₀ ∧
          V.app π₁ C₀ = C₀ ∧ ∀ x, V.mem x Y' → V.app c₀ x = V.app g₁ (V.app π₁ x)) := by
  obtain ⟨b,q,r⟩ := s₃.selected h v x o bw kw nw mw lt a u₁ u₂ l₀ cm cm' im em oη we le agree
  have g := u₁.generators (s₃.generatorsAt h v x o bw kw)
  obtain ⟨A',T',p,i',g₁,d⟩ := q.compare g (fun φ => u₁.short (s₃.chooseAt h v x o bw kw φ))
  obtain ⟨I₁,y,_,t⟩ := d.footprint q
  refine ⟨b,A',T',p,i',g₁,I₁,q,r,d,y,t,fun _ z => d.strict.restrict d.forward z,
    fun _ z => q.high.restrict d.returnMap z,?_⟩
  intro Z p' w z eq chart rc w₁ hw e₁ tr
  rw [next] at eq
  exact (s₃.margin h v x o bw kw nw lt a).strictFold q.high d.returnMap z eq chart rc w₁ hw
    (s₃.aboveWidth nw o e₁) tr

end IU13B2.Dyadic.InternalTree.Loom
