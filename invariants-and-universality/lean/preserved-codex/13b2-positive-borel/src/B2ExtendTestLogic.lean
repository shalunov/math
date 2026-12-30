import B2ExtendTestContext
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


variable {C₁ C₂ D₁ D₂ : V.obj → Prop}

theorem testContext.neg (c : testContext V n X Y U W H) (h : rowAssertion V U W H C₁ C₂) :
    rowAssertion V U W H (fun s => ¬ C₁ s) (fun t => ¬ C₂ t) := by
  obtain ⟨D,E,u,v,w⟩ := h
  obtain ⟨_,a⟩ := Emb.difference V U D
  obtain ⟨_,b⟩ := Emb.difference V W E
  exact ⟨_,_,c.algebra.neg _ _ u _ _ a b,fun _ l => by rw [a,and_iff_right l,v _ l],
    fun _ l => by rw [b,and_iff_right l,w _ l]⟩

theorem testContext.and (c : testContext V n X Y U W H) (h : rowAssertion V U W H C₁ C₂)
    (g : rowAssertion V U W H D₁ D₂) :
    rowAssertion V U W H (fun s => C₁ s ∧ D₁ s) (fun t => C₂ t ∧ D₂ t) := by
  obtain ⟨D,E,u,v,w⟩ := h
  obtain ⟨A,B,u',v',w'⟩ := g
  obtain ⟨_,a⟩ := Emb.intersection V D A
  obtain ⟨_,b⟩ := Emb.intersection V E B
  exact ⟨_,_,c.algebra.conj _ _ _ _ u u' _ _ a b,
    fun _ l => by rw [a,v _ l,v' _ l],fun _ l => by rw [b,w _ l,w' _ l]⟩

theorem testContext.imp (c : testContext V n X Y U W H) (h : rowAssertion V U W H C₁ C₂)
    (g : rowAssertion V U W H D₁ D₂) :
    rowAssertion V U W H (fun s => C₁ s → D₁ s) (fun t => C₂ t → D₂ t) :=
  (c.neg (c.and h (c.neg g))).congr (by intros; tauto) (by intros; tauto)

theorem testContext.existsCol (c : testContext V n X Y U W H)
    (k : V.mem i n) (h : rowAssertion V U W H C₁ C₂) :
    rowAssertion V U W H (fun s => ∃ t, C₁ t ∧ IU13B1.Large.column V n X s t i)
      (fun s => ∃ t, C₂ t ∧ IU13B1.Large.column V n Y s t i) := by
  obtain ⟨D,E,u,v,w⟩ := h
  obtain ⟨l,r,_⟩ := (c.family _ _).mp u
  obtain ⟨_,a⟩ := IU13B1.Large.Lift.project_set c.left l i
  obtain ⟨_,b⟩ := IU13B1.Large.Lift.project_set c.right r i
  refine ⟨_,_,c.algebra.some _ k _ _ u _ _ a b,?_,?_⟩
  · intro s _
    rw [a]
    exact exists_congr fun t => and_congr_left fun q => v _ ((c.left _).mpr q.2.1)
  intro s _
  rw [b]
  exact exists_congr fun t => and_congr_left fun q => w _ ((c.right _).mpr q.2.1)

end IU13B2.Dyadic.InternalTree.Loom
