import B2InsideTables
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


theorem innerAtom.cut {b : Bool} (g : codes V n A U)
    (w : V.mem i n) (z : V.mem k n) (t : atom V U D i k (b = true)) :
    innerCut V (innerAtom V b) U i k U D := by
  refine ⟨fun _ a => ((t _).mp a).1,?_⟩
  intro f v
  have m := (g _).mp v
  rw [t, and_iff_right v]
  have eq : ((b = true ∧ V.app f i = V.app f k) ∨ (¬b = true ∧ V.mem (V.app f i) (V.app f k))) ↔
      testAt V b (V.app f i) (V.app f k) := by cases b <;> simp [testAt]
  rw [eq]
  refine ⟨fun h => ⟨_,(m.2 _ w).2,_,(m.2 _ z).2,h⟩,?_⟩
  rintro ⟨x,a,y,c,h⟩
  rwa [map_at m a,map_at m c]

theorem innerMinus.cut (p : minus V U D E) : innerCut V (innerMinus V) U D U U E :=
  ⟨fun _ l => ((p _).mp l).1, fun _ l => (p _).trans (and_iff_right l)⟩

theorem innerAnd.cut (p : meet V U D E) : innerCut V (innerAnd V) U D U U E :=
  ⟨fun _ l => ((p _).mp l).1, fun _ l => (p _).trans (and_iff_right l)⟩

theorem innerProj.cut (g : codes V n A U) (s : V.sub D U)
    (t : IU13B1.Large.project V n A D i E) : innerCut V (innerProj V) U D n i E := by
  have p := chartProject.read g s t
  exact ⟨fun _ l => ((p _).mp l).1, fun _ l => (p _).trans (and_iff_right l)⟩

theorem innerEmbedding.agreement (e : innerEmbedding V X Y j)
    (u : V.mem U X) (c : codes V n A U) (d : codes V n (V.app j A) (V.app j U))
    (w : V.sub n X) (f : ∀ i, V.mem i n → V.app j i = i)
    (a : V.mem A X) (p : V.mem x U) (q : V.mem y (V.app j U))
    (m : ∀ i, V.mem i n → V.app y i = V.app j (V.app x i)) : y = V.app j x := by
  have hx := e.tx _ u _ p
  have r : V.mem (V.app j x) (V.app j U) :=
    (e.read (relativeTicket.mem V 0 1) (push x (V.env U)) (by rintro (_|i); exact hx; exact u)).mp p
  have h := (c _).mp p
  have b := (d _).mp q
  have v : V.Map (V.app j x) n (V.app j A) := (d _).mp r
  apply V.map_ext b v
  intro i l
  have z := e.tx _ a _ (h.2 _ l).1
  have g : V.atPair (V.app j x) (V.app j i) (V.app j (V.app x i)) :=
    (e.read (relativeTicket.atPair V 0 1 2) (push x (push i (V.env (V.app x i))))
      (by rintro (_|_|t); exact hx; exact w _ l; exact z)).mp (h.2 _ l).2
  rw [f _ l] at g
  exact (m i l).trans (map_at v g).symm

end IU13B2.Dyadic.InternalTree.Loom
