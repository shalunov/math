import B2ChartDiagram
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


/-- Neeman, Remark 1.21. The inputs are the two arrows and the earlier
    charts. A direct image needs no label. The second alternative uses
    the actual evaluation graph and requires a unique value there. -/
def chartAction (V : ZFCModel.{0}) (D i j π σ x y : V.obj) :=
  ∃ g g', V.atPair π g g' ∧
    ((V.atPair i g x ∧ V.atPair j g' y) ∨
      ∃ a b s t, V.atPair i g a ∧ V.atPair j g' b ∧ V.mem s D ∧ V.atPair σ s t ∧
        V.atPair a s x ∧ V.atPair b t y ∧ ∀ z, V.atPair b t z → z = y)

def chartComputation (V : ZFCModel.{0}) (D i j π σ τ : V.obj) :=
  ∀ x y, V.atPair τ x y ↔ chartAction V D i j π σ x y

theorem chartComputation.unique (p : chartComputation V D i j π σ τ)
    (q : chartComputation V D i j π σ ρ)
    (m : V.Map τ X Y) (l : V.Map ρ X Y) : τ = ρ := by
  apply V.map_ext m l
  intro x z
  exact map_at m ((p _ _).mpr ((q _ _).mp (l.2 _ z).2))

def chartSource (V : ZFCModel.{0}) (z X Z j y : V.obj) :=
  ∃ g s, z = V.ordered g s ∧ V.mem g X ∧
    (V.atPair j g y ∨ (V.mem s Z ∧ ∃ b, V.atPair j g b ∧ V.atPair b s y ∧
      ∀ w, V.atPair b s w → w = y))

def chartFinds (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ X Z j y, V.mem X A → V.mem Z A → V.mem j A → V.mem y A →
    (∃ z, chartSource V z X Z j y) → ∃ z, V.mem z A ∧ chartSource V z X Z j y

theorem chartFinds.hull (V : ZFCModel.{0}) (params : List V.obj) :
    ∃ P A T f, chartHull V P A T f ∧ chartFinds V A ∧ ∀ x ∈ params, V.mem x A := by
  have r : chartRequires V (chartFinds V) :=
    chartFour (chartSource V) (by unfold chartSource; sets16410)
  obtain ⟨P,A,T,f,c,m,q,t,a⟩ := ((chartRules.available V).both r).realize params
  exact ⟨P,A,T,f,⟨c,m,t⟩,a,q⟩

theorem chartFinds.reps (d : chartFinds V A) (h : chartHull V P A T f)
    (xa : V.mem X A) (za : V.mem Z A) (ja : V.mem j A)
    (m : V.Map j X Y) (r : NominalSpan V X Y j Z)
    (a : V.mem y A) (u : V.mem y Y) :
    ∃ g s, V.mem g A ∧ V.mem s A ∧ V.mem g X ∧
      (V.atPair j g y ∨ (V.mem s Z ∧ V.atPair (V.app j g) s y ∧
        ∀ w, V.atPair (V.app j g) s w → w = y)) := by
  obtain ⟨_,p,g,s,rfl,l,v⟩ := d X Z j y xa za ja a (by
    rcases r _ u with ⟨g,z,rfl⟩|⟨g,s,z,t,_,e,w⟩
    · exact ⟨_,g,g,rfl,z,.inl (m.2 _ z).2⟩
    exact ⟨_,g,s,rfl,z,.inr ⟨t,_,(m.2 _ z).2,e,w⟩⟩)
  obtain ⟨b,c⟩ := h.c.unpack p
  refine ⟨g,s,b,c,l,v.imp_right ?_⟩
  rintro ⟨z,b',e,k,w⟩
  rw [map_at m e]
  exact ⟨z,k,w⟩


end IU13B2.Dyadic.InternalTree.Loom
