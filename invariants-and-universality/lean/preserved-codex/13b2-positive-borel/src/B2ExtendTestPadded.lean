import B2ExtendTestEnough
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


variable {C₁ C₂ D₁ D₂ : (Nat → V.obj) → Prop}

theorem paddedTest.imp (a : paddedTest V n X Y C₁ C₂) (b : paddedTest V n X Y D₁ D₂) :
    paddedTest V n X Y (fun s => C₁ s → D₁ s) (fun s => C₂ s → D₂ s) := by
  obtain ⟨k,p⟩ := a
  obtain ⟨l,q⟩ := b
  exact ⟨max k l,fun _ _ _ _ c sub _ w f =>
    c.imp (p _ _ _ _ c sub _ w (f.narrow (le_max_left _ _))) (q _ _ _ _ c sub _ w
      (f.narrow (le_max_right _ _)))⟩

theorem paddedTest.neg (a : paddedTest V n X Y C₁ C₂) :
    paddedTest V n X Y (fun s => ¬ C₁ s) (fun s => ¬ C₂ s) := by
  obtain ⟨k,p⟩ := a
  exact ⟨k,fun _ _ _ _ c sub _ w f => c.neg (p _ _ _ _ c sub _ w f)⟩

theorem paddedTest.congr (a : paddedTest V n X Y C₁ C₂)
    (p : ∀ s, (∀ i, V.mem (s i) X) → (C₁ s ↔ D₁ s))
    (q : ∀ s, (∀ i, V.mem (s i) Y) → (C₂ s ↔ D₂ s)) :
    paddedTest V n X Y D₁ D₂ := by
  obtain ⟨k,z⟩ := a
  exact ⟨k,fun _ _ _ _ c sub _ w f => (z _ _ _ _ c sub _ w f).congr
    (fun _ v => p _ (fun i => (((c.left _).mp v).2 _ (w i).1).1))
    (fun _ v => q _ (fun i => (((c.right _).mp v).2 _ (w i).1).1))⟩

theorem paddedTest.some (a : paddedTest V n X Y C₁ C₂) :
    paddedTest V n X Y (fun s => ∃ x, V.mem x X ∧ C₁ (push x s))
      (fun s => ∃ x, V.mem x Y ∧ C₂ (push x s)) := by
  obtain ⟨k,p⟩ := a
  refine ⟨k+1,?_⟩
  intro m U W H c sub r h f
  obtain ⟨i,l,ne,q⟩ := f.take
  have t : ∀ j, V.mem (push i r j) m ∧ ¬V.mem (push i r j) n := by rintro (_|j); exact l; exact h j
  exact (c.existsCol l.1 (p _ _ _ _ c sub _ t q)).congr
    (fun _ y => freshSlots.existsCol l.1 (fun j => (h j).1) ne ((c.left _).mp y) C₁)
    (fun _ y => freshSlots.existsCol l.1 (fun j => (h j).1) ne ((c.right _).mp y) C₂)

theorem paddedTest.all (a : paddedTest V n X Y C₁ C₂) :
    paddedTest V n X Y (fun s => ∀ x, V.mem x X → C₁ (push x s))
      (fun s => ∀ x, V.mem x Y → C₂ (push x s)) :=
  a.neg.some.neg.congr (by intros; simp) (by intros; simp)

theorem paddedTest.and (a : paddedTest V n X Y C₁ C₂) (b : paddedTest V n X Y D₁ D₂) :
    paddedTest V n X Y (fun s => C₁ s ∧ D₁ s) (fun s => C₂ s ∧ D₂ s) :=
  (a.imp b.neg).neg.congr (by intros; tauto) (by intros; tauto)


theorem slotTest.pad (h : slotTest V X Y C₁ C₂) (n : V.obj) :
    paddedTest V n X Y C₁ C₂ := by
  obtain ⟨k,p⟩ := h
  exact ⟨k,fun _ _ _ _ c _ _ a b => p _ _ _ _ c _ (fun i => (a i).1)
    (b.fresh (fun j => .inr ⟨j,rfl⟩))⟩

end IU13B2.Dyadic.InternalTree.Loom
