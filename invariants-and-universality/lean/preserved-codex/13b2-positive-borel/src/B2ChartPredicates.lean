import B2ChartFinite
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


def chartColumn (V : ZFCModel.{0}) (n s t i : V.obj) :=
  ∀ k x y, V.mem k n → k ≠ i → V.atPair s k x → V.atPair t k y → x = y

theorem chartColumn.iff (m : V.Map a n X) (l : V.Map b n X) :
    chartColumn V n a b i ↔ column V n X a b i := by
  refine ⟨fun u => ⟨m,l,fun k z d => u k _ _ z d (m.2 _ z).2 (l.2 _ z).2⟩,?_⟩
  intro u k x y z d g h
  exact (map_at m g).symm.trans ((u.2.2 _ z d).trans (map_at l h))

def chartProject (V : ZFCModel.{0}) (P U D n i : V.obj) :=
  ∀ s, V.mem s P ↔ V.mem s U ∧ ∃ t, V.mem t D ∧ chartColumn V n s t i

theorem chartProject.read (c : codes V n X U) (d : V.sub D U)
    (p : IU13B1.Large.project V n X D i P) : chartProject V P U D n i := by
  intro a
  rw [p]
  constructor
  · rintro ⟨t,m,z⟩
    exact ⟨(c _).mpr z.1,t,m,(chartColumn.iff z.1 z.2.1).mpr z⟩
  rintro ⟨u,t,m,z⟩
  exact ⟨t,m,(chartColumn.iff ((c _).mp u) ((c _).mp (d _ m))).mp z⟩

def chartAtom (V : ZFCModel.{0}) (D U i j : V.obj) (b : Prop) :=
  ∀ s, V.mem s D ↔ V.mem s U ∧ ∃ x y, V.atPair s i x ∧ V.atPair s j y ∧
    ((b ∧ x = y) ∨ (¬ b ∧ V.mem x y))

theorem chartAtom.read (c : codes V n X U) (a₁ : V.mem i n) (a₂ : V.mem j n)
    {d : Prop} (p : atom V U D i j d) : chartAtom V D U i j d := by
  intro s
  rw [p]
  constructor
  · rintro ⟨u,h⟩
    have m := (c _).mp u
    exact ⟨u,_,_,(m.2 _ a₁).2,(m.2 _ a₂).2,h⟩
  rintro ⟨u,x,y,e,g,h⟩
  have m := (c _).mp u
  rw [← map_at m e,← map_at m g] at h
  exact ⟨u,h⟩


end IU13B2.Dyadic.InternalTree.Loom
