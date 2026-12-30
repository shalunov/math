import B2OwnAlgebraGenerate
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


/-- An indexed table of binary graphs with a single fixed product bound. -/
def graphSections (V : ZFCModel.{0}) (K D W Q L : V.obj) (P : V.obj → V.obj → V.obj → Prop) :=
  V.Map L K (V.power Q) ∧ ∀ x, V.mem x K → ∀ t, V.mem t D → ∀ y,
    V.atPair (V.app L x) t y ↔ V.mem y W ∧ P x t y

theorem graphSections.build {P : V.obj → V.obj → V.obj → Prop}
    (q : V.Product D W Q)
    (r : V.Rel K Q R (fun x z => ∃ t y, z = V.ordered t y ∧ P x t y)) :
    ∃ L, graphSections V K D W Q L P := by
  obtain ⟨_,m⟩ := V.relate K (V.power Q) (push Q (V.env R))
    (fun s => ∀ z, V.mem z (s 1) ↔ V.mem z (s 2) ∧ V.atPair (s 3) (s 0) z) (by sets16410)
  change V.Rel K (V.power Q) _ (fun x A => ∀ z, V.mem z A ↔ V.mem z Q ∧ V.atPair R x z) at m
  obtain ⟨L,p,e⟩ := select m (by
    intro x u
    obtain ⟨A,d⟩ := V.cut Q (push R (V.env x)) (fun s => V.atPair (s 1) (s 2) (s 0)) (by sets16410)
    exact ⟨A,(V.laws.power_spec _ _).mpr (fun _ a => ((d _).mp a).1),d⟩)
  refine ⟨L,p,?_⟩
  intro x u t b y
  change V.mem (V.ordered t y) _ ↔ _
  rw [e _ u]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨t',y',g,l⟩ := (r.2 _ _ u z).mp h
    obtain ⟨rfl,rfl⟩ := ordered_inj g
    exact ⟨((product_entry q _ _).mp z).2,l⟩
  rintro ⟨a,c⟩
  have z := (product_entry q _ _).mpr ⟨b,a⟩
  exact ⟨z,(r.2 _ _ u z).mpr ⟨t,y,rfl,c⟩⟩

theorem graphSections.operation {P : V.obj → V.obj → V.obj → Prop}
    (r : graphSections V K (V.power D) W Q L P) (d : V.Product V.omega κ D)
    (u : V.mem x K) (w : V.mem n V.omega) (l : V.obj → V.obj)
    (a : ∀ t, risingTuple V n κ t → V.mem (l t) W ∧ ∀ y, P x t y ↔ y = l t) :
    wordOperation V κ W n (V.app L x) ∧
      ∀ t, risingTuple V n κ t → V.app (V.app L x) t = l t := by
  have b (t) (m : risingTuple V n κ t) : soleValue V (V.app L x) t (l t) := by
    have e := r.2 _ u _ (finiteWord.bound d w m.1)
    exact ⟨(e _).mpr ⟨(a t m).1,((a _ m).2 _).mpr rfl⟩,
      fun y z => ((a _ m).2 _).mp ((e _).mp z).2⟩
  have eq (t) (m : risingTuple V n κ t) := V.laws.application _ _ _ (b _ m).1 (b _ m).2
  refine ⟨?_,eq⟩
  intro t m
  rw [eq t m]
  exact ⟨(a _ m).1,(b _ m).1,fun _ y => ((b _ m).2 _ y).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
