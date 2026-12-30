import B2ChartPredicates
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


def chartRules (V : ZFCModel.{0}) (A : V.obj) :=
  (∀ x y, V.mem x A → V.mem y A → V.mem (V.adjoin x y) A) ∧
  (∀ x y, V.mem x A → V.mem y A → (∃ z, V.atPair x y z) → ∃ z, V.mem z A ∧ V.atPair x y z) ∧
  (∀ n X U, V.mem n A → V.mem X A → codes V n X U → V.mem U A) ∧
  (∀ U i j D, V.mem U A → V.mem i A → V.mem j A →
    ∀ b : Prop, chartAtom V D U i j b → V.mem D A) ∧
  (∀ U D Y, V.mem U A → V.mem D A → minus V U D Y → V.mem Y A) ∧
  (∀ D E Y, V.mem D A → V.mem E A → meet V D E Y → V.mem Y A) ∧
  (∀ U D n i P, V.mem U A → V.mem D A → V.mem n A → V.mem i A →
    chartProject V P U D n i → V.mem P A) ∧
  ∀ D n s i, V.mem D A → V.mem n A → V.mem s A → V.mem i A →
    (∃ t, V.mem t D ∧ chartColumn V n s t i) → ∃ t, V.mem t A ∧ V.mem t D ∧ chartColumn V n s t i

theorem chartRules.available (V : ZFCModel.{0}) : chartRequires V (chartRules V) := by
  have r := chartTwo (V := V) (fun z x y => V.atPair x y z) (by sets16410)
  have t := chartTwo (V := V) (fun z n X => codes V n X z) (by unfold codes; sets16410)
  have e := chartFour (V := V) (fun z U i j _ => chartAtom V z U i j True)
    (by unfold chartAtom; simp only [true_and,not_true_eq_false,false_and,or_false]; sets16410)
  have m := chartFour (V := V) (fun z U i j _ => chartAtom V z U i j False)
    (by unfold chartAtom; simp only [not_false_eq_true,true_and,false_and,false_or]; sets16410)
  have u := chartTwo (V := V) (fun z U D => minus V U D z) (by unfold minus; sets16410)
  have v := chartTwo (V := V) (fun z D E => meet V D E z) (by unfold meet; sets16410)
  have w := chartFour (V := V) (chartProject V) (by unfold chartProject chartColumn; sets16410)
  have a := chartFour (V := V) (fun t D n s i => V.mem t D ∧ chartColumn V n s t i)
    (by unfold chartColumn; sets16410)
  apply ((chartAdjoins V).both (r.both (t.both (e.both (m.both (u.both (v.both
    (w.both a)))))))).weaken
  rintro A ⟨j,r₁,t₁,e₁,m₁,u₁,v₁,w₁,a₁⟩
  refine ⟨j,r₁,?_,?_,?_,?_,?_,a₁⟩
  · intro n X U n₁ x₁ p
    obtain ⟨z,za,g⟩ := t₁ _ _ n₁ x₁ ⟨U,p⟩
    exact V.laws.ext z U (fun x => (g x).trans (p x).symm) ▸ za
  · intro U i k D b c d f p
    by_cases l : f
    · rw [show f = True from propext (iff_true_intro l)] at p
      obtain ⟨z,za,g⟩ := e₁ _ _ _ _ b c d d ⟨D,p⟩
      exact V.laws.ext z D (fun x => (g x).trans (p x).symm) ▸ za
    rw [show f = False from propext (iff_false_intro l)] at p
    obtain ⟨z,za,g⟩ := m₁ _ _ _ _ b c d d ⟨D,p⟩
    exact V.laws.ext z D (fun x => (g x).trans (p x).symm) ▸ za
  · intro U D Y b c p
    obtain ⟨z,za,g⟩ := u₁ _ _ b c ⟨Y,p⟩
    exact V.laws.ext z Y (fun x => (g x).trans (p x).symm) ▸ za
  · intro D E Y b c p
    obtain ⟨z,za,g⟩ := v₁ _ _ b c ⟨Y,p⟩
    exact V.laws.ext z Y (fun x => (g x).trans (p x).symm) ▸ za
  intro U D n i P b c d q p
  obtain ⟨z,za,g⟩ := w₁ _ _ _ _ b c d q ⟨P,p⟩
  exact V.laws.ext z P (fun x => (g x).trans (p x).symm) ▸ za


end IU13B2.Dyadic.InternalTree.Loom
