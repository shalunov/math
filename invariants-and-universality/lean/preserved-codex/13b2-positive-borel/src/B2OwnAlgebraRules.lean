import B2OwnAlgebraFunction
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


def graphBank (V : ZFCModel.{0}) (B Q A : V.obj) :=
  ∀ x, V.mem x A ↔ V.mem x B ∧ V.mem x (V.power Q)

theorem graphBank.make (V : ZFCModel.{0}) (B Q : V.obj) :
    ∃ A, graphBank V B Q A :=
  V.cut B (V.env (V.power Q)) (fun s => V.mem (s 0) (s 1)) (by sets16410)

theorem graphBank.image (r : graphBank V B Q A) (v : takesValues V B L)
    (m : V.Map L K (V.power Q)) (a : V.mem x K) (b : V.mem x B) : V.mem (V.app L x) A :=
  (r _).mpr ⟨v _ _ b (soleValue.fromMap m a),(m.2 _ a).1⟩

theorem graphBank.actions (d : V.Product V.omega κ D) (q : V.Product (V.power D) W Q)
    (p : V.Product W W P) (ops : List V.obj) (h : ∀ R ∈ ops, V.Map R P W) :
    ∃ params : List V.obj, ∀ B A, graphBank V B Q A → orderedClosed V B →
      (∀ L ∈ params, takesValues V B L) → ∀ R ∈ ops, actsOnWords V κ W A R := by
  induction ops with
  | nil => exact ⟨[],fun _ _ _ _ _ _ t => by simp at t⟩
  | cons R ops ih =>
    obtain ⟨params,l⟩ := ih (fun y v => h y (List.mem_cons_of_mem _ v))
    obtain ⟨K,k⟩ := V.cartesian (V.power Q) (V.power Q)
    obtain ⟨L,r⟩ := pointwiseRule.table q K R
    refine ⟨L :: params,?_⟩
    intro B A t z e X j
    rcases List.mem_cons.mp j with rfl|m
    · intro n f g w a b u v
      obtain ⟨a₀,a₁⟩ := (t _).mp a
      obtain ⟨b₀,b₁⟩ := (t _).mp b
      have s := (product_entry k _ _).mpr ⟨a₁,b₁⟩
      exact ⟨_,t.image (e _ (by simp)) r.1 s (z _ _ a₀ b₀),
        pointwiseRule.action p (h _ (by simp)) r d s w u v⟩
    exact l B A t z (fun _ b => e _ (List.mem_cons_of_mem _ b)) X m

end IU13B2.Dyadic.InternalTree.Loom
