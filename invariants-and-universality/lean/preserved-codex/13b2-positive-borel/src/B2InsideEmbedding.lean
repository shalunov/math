import B2InsideVaught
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


structure innerEmbedding (V : ZFCModel.{0}) (X Y j : V.obj) : Prop where
  tx : V.isTrans X
  ty : V.isTrans Y
  map : V.Map j X Y
  inj : V.InjOn j X
  truth : ∀ φ : Formula, ∀ s : Nat → V.obj, (∀ i, V.mem (s i) X) →
    (innerTruth V X φ s ↔ innerTruth V Y φ (V.app j ∘ s))

theorem innerEmbedding.ofFull (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y) :
    innerEmbedding V X Y j := by
  refine ⟨a,b,e.1,e.2.1,?_⟩
  intro φ s w
  obtain ⟨n,u⟩ := innerWidth V φ
  have h : relativeTicket V (fun X s => innerTruth V X φ s) := ⟨φ,fun _ _ _ _ => Iff.rfl⟩
  exact (u X s _ (fun i l => (ite_eq_left l).symm)).trans
    ((h.move (s:=s) e a b n (w 0) (fun i _ => w i)).trans
      (u Y _ _ (fun i l => ite_eq_left l)))

theorem innerEmbedding.read {C : Pred V} (e : innerEmbedding V X Y j) (p : relativeTicket V C)
    (s : Nat → V.obj) (w : ∀ i, V.mem (s i) X) : C X s ↔ C Y (V.app j ∘ s) := by
  obtain ⟨φ,h⟩ := p
  exact (h _ e.tx _ w).symm.trans ((e.truth φ s w).trans
    (h _ e.ty _ (fun i => (e.map.2 _ (w i)).1)))

theorem innerEmbedding.lifted (e : Elementary V A X j) (a : V.isTrans A)
    (h : innerIso V X B T f) (m : V.Map j A B) :
    ∃ g, innerEmbedding V A T g ∧ ∀ x, V.mem x A → V.app g x = V.app f (V.app j x) := by
  obtain ⟨g,u,v⟩ := actual_seed_pull_function m h.map
  have d x (w : V.mem x A) := seed_pull_function_read m h.map u v w
  refine ⟨g,⟨a,h.target,u,?_,?_⟩,d⟩
  · intro x y w z l
    rw [d _ w,d _ z] at l
    exact e.2.1 _ _ w z (h.inj _ _ (m.2 _ w).1 (m.2 _ z).1 l)
  intro φ s w
  have eq : V.app f ∘ (V.app j ∘ s) = V.app g ∘ s := funext fun i => (d _ (w i)).symm
  rw [← eq]
  exact ((innerEmbedding.ofFull e a h.trans).truth _ _ w).trans
    (h.vaught φ _ (fun i => (m.2 _ (w i)).1))

end IU13B2.Dyadic.InternalTree.Loom
