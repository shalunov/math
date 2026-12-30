import B2OwnInspectSite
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


def alignedFields (V : ZFCModel.{0}) (κ U Z F D R π : V.obj) (s t : Nat → V.obj) :=
  ∃ u, wordContext V κ Z u ∧ termReading V U Z F D R u s ∧ (fun n => V.app π (u n)) = t

theorem sampleView.fields (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R) :
    alignedFields V κ U Z F D R π s s :=
  ⟨t,p.run.slots.context p.run.towordStretch,p.run.slots.read p.run.towordStretch _ _,
    funext fun n => (p.run.slots n).2⟩

theorem sampleView.more (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    {l r : Nat → V.obj} (f : alignedFields V κ U Z F D R π l r) (g : atSample V U Z F D R π x y) :
    alignedFields V κ U Z F D R π (push x l) (push y r) := by
  obtain ⟨u,c,h,rfl⟩ := f
  obtain ⟨a,b,rfl⟩ := g
  refine ⟨_,c.add p.run.towordSystem b.code,h.cons b,?_⟩
  funext n
  cases n <;> rfl

theorem sampleView.transfer (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    {l r : Nat → V.obj} (f : alignedFields V κ U Z F D R π l r)
    {φ : Formula} (h : φ ∈ inspectTests) :
    sharpClassSat V.mem (fun y => V.mem y Y) r φ ↔ sharpClassSat V.mem (fun x => V.mem x X) l φ := by
  obtain ⟨u,c,b,rfl⟩ := f
  exact (p.run.test φ h D R u l p.place c b).symm

theorem sampleView.shared (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    {l r : Nat → V.obj} (f : alignedFields V κ U Z F D R π l r)
    (a : ∀ n, V.mem (r n) Y)
    {T₀ : ∀ M : ZFCModel.{0}, M.obj → (Nat → M.obj) → Prop}
    (g : emCrossCommon T₀) (h : g.choose ∈ inspectTests) : T₀ V Y r ↔ T₀ V X l := by
  have b (n) : V.mem (l n) X := by
    obtain ⟨u,c,w,rfl⟩ := f
    exact (p.run.slice.2 _ _ _ _ p.place (w n)).mp (a n)
  exact (g.choose_spec V Y p.run.new.domain.tr _ a).symm.trans
    ((p.transfer f h).trans (g.choose_spec V X p.run.old.domain.tr _ b))

end IU13B2.Dyadic.InternalTree.Loom
