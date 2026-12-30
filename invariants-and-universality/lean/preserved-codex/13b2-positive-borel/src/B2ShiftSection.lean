import B2SignedDescent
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

/-- The value of the actual section after a shift, including arguments
    that are not in the pointwise image of the old section. -/
theorem section_image (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (z : V.mem Q X) (ix : V.mem m X) (a : V.mem H X)
    (p : ∀ x, V.atPair Q m x ↔ V.mem x H) :
    ∀ x, V.mem x Y → (V.atPair (V.app j Q) (V.app j m) x ↔ V.mem x (V.app j H)) := by
  have h := e.transfer3 (((graphIn_adm V 0 1 3 (by decide) (by decide) (by decide)).iff
    (Emb.member V 3 2)).all 3) z ix a
  have q : ∀ x, V.mem x Y → (graphIn V Y (V.app j Q) (V.app j m) x ↔ V.mem x (V.app j H)) := by
    apply h.mp
    change ∀ x, V.mem x X → (graphIn V X Q m x ↔ V.mem x H)
    exact fun _ u => (graphIn_iff tx z ix u).trans (p _)
  exact fun _ v => (graphIn_iff ty (e.1.2 _ z).1 (e.1.2 _ ix).1 v).symm.trans (q _ v)

def sectionBelow (V : ZFCModel.{0}) (X P κ U : V.obj) :=
  ∀ β, V.mem β X → ∀ x, V.mem x X →
    V.mem β κ → graphIn V X P β x → graphIn V X U β x

theorem sectionBelow.form (V : ZFCModel.{0}) :
    Adm V (fun X v => sectionBelow V X (v 0) (v 1) (v 2)) := by
  have a := graphIn_adm V 0 3 4 (by decide) (by decide) (by decide)
  have b := graphIn_adm V 2 3 4 (by decide) (by decide) (by decide)
  refine (((Emb.member V 3 1).imp (a.imp b)).all 4 |>.all 3).congr ?_
  intro X s
  simp (disch := decide) only [sectionBelow,Function.update_self,Function.update_of_ne]

theorem sectionBelow.move (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (hx : V.mem P X) (kx : V.mem κ X) (ux : V.mem U X)
    (p : ∀ ν x, V.mem ν κ → V.atPair P ν x → V.atPair U ν x)
    (a : V.mem β Y) (b : V.mem x Y) (c : V.mem β (V.app j κ)) :
    V.atPair (V.app j P) β x → V.atPair (V.app j U) β x := by
  have s : sectionBelow V X P κ U := by
    intro k v t w i q
    exact (graphIn_iff tx ux v w).mpr (p _ _ i ((graphIn_iff tx hx v w).mp q))
  have r : sectionBelow V Y (V.app j P) (V.app j κ) (V.app j U) :=
    (e.transfer3 (sectionBelow.form V) hx kx ux).mp s
  exact fun q => (graphIn_iff ty (e.1.2 _ ux).1 a b).mp
    (r _ a _ b c ((graphIn_iff ty (e.1.2 _ hx).1 a b).mpr q))

end IU13B2.Dyadic.InternalTree.Loom
