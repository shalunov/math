import B2OwnUnpadHorizontal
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


structure pointRange (V : ZFCModel.{0}) (κ π L I : V.obj) : Prop where
  sub : V.sub I κ
  size : V.AtMost κ I
  hit : ∀ x, V.mem x I → ∃ i, V.mem i κ ∧ shiftPoint V π L i = x

theorem inspection.increasing (r : inspection V κ H γ β B X Y K J U N Z F T π L A s t)
    (a : V.mem i κ) (b : V.mem j κ) :
    V.mem (shiftPoint V π L i) (shiftPoint V π L j) ↔ V.mem i j := by
  refine ⟨?_,r.letters.order r.towordStretch a b⟩
  intro d
  rcases r.ord.2.2 _ _ a b with e|e|e
  · subst j
    exact (no_self_at _ d).elim
  · exact e
  exact (no_self_at _ ((r.ordinal a).1 _ (r.letters.order r.towordStretch b a e) _ d)).elim

theorem inspection.range (r : inspection V κ H γ β B X Y K J U N Z F T π L A s t) :
    ∃ I, pointRange V κ π L I := by
  obtain ⟨_,w⟩ := V.relate κ κ (push L (V.env π))
    (fun s => ∃ x, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) x (s 1)) (by sets16410)
  change V.Rel κ κ _ (fun i y => ∃ x, V.atPair L i x ∧ V.atPair π x y) at w
  obtain ⟨f,m,e⟩ := select w (fun i a => ⟨_,(r.high _ a).2.2,_,(r.letters.map.2 _ a).2,
    (r.map.2 _ (r.letters.map.2 _ a).1).2⟩)
  have g i (a : V.mem i κ) : shiftPoint V π L i = V.app f i := by
    obtain ⟨x,u,v⟩ := e _ a
    unfold shiftPoint
    rw [map_at r.letters.map u,map_at r.map v]
  obtain ⟨I,k,b,t⟩ := coloredRange m
  refine ⟨I,k,⟨f,b,?_⟩,?_⟩
  · intro i j a b eq
    rw [←g _ a,←g _ b] at eq
    rcases r.ord.2.2 _ _ a b with h|h|h
    · exact h
    · exact (no_self_at _ (eq ▸ (r.increasing a b).mpr h : V.mem (shiftPoint V π L j)
        (shiftPoint V π L j))).elim
    exact (no_self_at _ (eq.symm ▸ (r.increasing b a).mpr h : V.mem (shiftPoint V π L i)
      (shiftPoint V π L i))).elim
  intro x d
  obtain ⟨i,a,rfl⟩ := t _ d
  exact ⟨i,a,g i a⟩

end IU13B2.Dyadic.InternalTree.Loom
