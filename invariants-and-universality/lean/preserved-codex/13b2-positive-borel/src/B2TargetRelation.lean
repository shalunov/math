import B2TowerInside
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

def fullRectangle (V : ZFCModel.{0}) (X A B P : V.obj) :=
  ∀ i, V.mem i X → ∀ x, V.mem x X → V.mem i A → V.mem x B → graphIn V X P i x

theorem fullRectangle.form (V : ZFCModel.{0}) :
    Adm V (fun X u => fullRectangle V X (u 0) (u 1) (u 2)) := by
  have g := graphIn_adm V 2 3 4 (by decide) (by decide) (by decide)
  refine ((((Emb.member V 3 0).imp ((Emb.member V 4 1).imp g)).all 4).all 3).congr ?_
  intro X s
  simp (disch := decide) only [fullRectangle,Function.update_self,Function.update_of_ne]

theorem fullRectangle.image (e : Elementary V X Y j) (tx : V.isTrans X)
    (ty : V.isTrans Y) (a : V.mem A X) (b : V.mem B X) (p : V.mem P X)
    (r : V.Product A B P) (u : V.mem i (V.app j A)) (v : V.mem x (V.app j B)) :
    V.atPair (V.app j P) i x := by
  have start : fullRectangle V X A B P :=
    fun _ w _ h s t => (graphIn_iff tx p w h).mpr ((product_entry r _ _).mpr ⟨s,t⟩)
  have hit : fullRectangle V Y (V.app j A) (V.app j B) (V.app j P) :=
    (e.transfer3 (fullRectangle.form V) a b p).mp start
  have iY := ty _ (e.1.2 _ a).1 _ u
  have xY := ty _ (e.1.2 _ b).1 _ v
  exact (graphIn_iff ty (e.1.2 _ p).1 iY xY).mp (hit i iY x xY u v)

def graphFiber (V : ZFCModel.{0}) (X P f C : V.obj) :=
  ∀ i, V.mem i X → ∀ x, V.mem x X → graphIn V X P i x →
    (graphIn V X C i x ↔ ∃ z, V.mem z X ∧ graphIn V X f i z ∧ V.mem x z)

theorem graphFiber.form (V : ZFCModel.{0}) :
    Adm V (fun X u => graphFiber V X (u 0) (u 1) (u 2)) := by
  have g := graphIn_adm V 2 3 4 (by decide) (by decide) (by decide)
  have p := graphIn_adm V 0 3 4 (by decide) (by decide) (by decide)
  have f := graphIn_adm V 1 3 5 (by decide) (by decide) (by decide)
  refine (((p.imp (g.iff ((f.and (Emb.member V 4 5)).some 5))).all 4).all 3).congr ?_
  intro X s
  simp (disch := decide) only [graphFiber,Function.update_self,Function.update_of_ne]


end IU13B2.Dyadic.InternalTree.Loom
