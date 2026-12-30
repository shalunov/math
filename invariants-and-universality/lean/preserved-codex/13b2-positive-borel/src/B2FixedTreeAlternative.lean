import B2FixedTreeSequence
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

theorem fixedOver.alternative {J' : V.obj} (d : fixedOver V L I J L' J' U' F')
    (r : chartRoster V L I J f E π R W) (c : chartCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L' V.empty = V.app H κ) :
    OriginalGoodAttemptLimit V (V.app f L) (V.app f I) π (V.app L V.empty) ∨
      ∃ D Z θ μ α, (∀ y, V.mem y D ↔ ActualAttemptNode V V.omega V.empty
        (V.app f I) E (V.app f J) π (V.app L V.empty) y) ∧
        fixedMeasure V (V.app L' V.empty) D Z θ μ ∧ fixedDrop V L' I J' U' α ∧
        ∀ k b, V.mem k V.omega → StageArrow V J' V.empty k b →
          V.mem (V.app W k) (V.app b D) ∧ V.app α k = V.app (V.app b μ) (V.app W k) := by
  have t := d.start
  rw [x] at t
  rcases c.fixedDichotomy l q h v t with a|⟨D,Z,θ,μ,t',m⟩
  · exact .inl a
  rw [← x] at m
  obtain ⟨α,g,s⟩ := d.sequence r c l q m t'
  exact .inr ⟨D,Z,θ,μ,α,t',m,g,fun _ _ w a => ⟨(d.atNode r c l q m t' w a).1,s _ _ w a⟩⟩

/-- The one hull and the one fixed target are selected before the rank
    dichotomy. The second outcome concerns the larger diagram only. -/
theorem chartTree.fixedAlternative {J' : V.obj} (g : chartTree V L I J U F)
    (d : fixedOver V L I J L' J' U' F')
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L' V.empty = V.app H κ)
    (q : chartBase V (V.app L V.empty)) (params : List V.obj) :
    ∃ P A T f π R E W, (∀ x ∈ params, V.mem x A) ∧
      chartCopy V L I J U F P A T f π R ∧ chartEnum V (V.app f L) T E ∧
      chartRoster V L I J f E π R W ∧
      (OriginalGoodAttemptLimit V (V.app f L) (V.app f I) π (V.app L V.empty) ∨
      ∃ D Z θ μ α, (∀ y, V.mem y D ↔ ActualAttemptNode V V.omega V.empty
        (V.app f I) E (V.app f J) π (V.app L V.empty) y) ∧
        fixedMeasure V (V.app L' V.empty) D Z θ μ ∧ fixedDrop V L' I J' U' α ∧
        ∀ k b, V.mem k V.omega → StageArrow V J' V.empty k b →
          V.mem (V.app W k) (V.app b D) ∧ V.app α k = V.app (V.app b μ) (V.app W k)) := by
  obtain ⟨P,A,T,f,π,R,E,W,s,c,l,r,_⟩ := g.prescribed q params
  exact ⟨P,A,T,f,π,R,E,W,s,c,l,r,d.alternative r c l q h v x⟩

end IU13B2.Dyadic.InternalTree.Loom
