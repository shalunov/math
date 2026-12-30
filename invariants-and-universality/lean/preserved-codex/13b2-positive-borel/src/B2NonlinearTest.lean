import B2NonlinearSquare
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
variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

/-- Every nonempty forward-closed family of reachable positions
    contains a position at which *all* admissible successor squares
    fail to lower the chosen internal label. The labels may be new. -/
theorem nonlinearTest
    (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (sub : V.sub B V.omega) (region : V.sub D B)
    (closed : ∀ i j, V.mem i D → V.mem j B → V.atPair I i j → V.mem j D)
    (nonempty : V.mem i D)
    (pos : CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j i) c₁)
    (m : N₀.Map p₁ (ι.j D) Y₁)
    (b : ∀ t, N₀.mem t (ι.j D) → N₀.mem (N₀.app p₁ t) (N₀.app (ι.j L) t)) :
    ∃ i c, V.mem i D ∧ CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j i) c ∧
      ∀ j f, V.mem j B → V.atPair I i j → StageArrow V J i j f →
        NominalOldStep ι (V.app L i) (V.app L j) f Q₀ c →
          ¬ N₀.mem (N₀.app p₁ (ι.j j)) (N₀.app (ι.j f) (N₀.app p₁ (ι.j i))) := by
  have w := lift_map ι lm
  rw [ι.natural] at w
  have y : ∀ i, N₀.mem i N₀.omega → N₀.sub (N₀.app (ι.j L) i) (ι.j A) := by
    intro k h
    obtain ⟨n,e,rfl⟩ := actual_inclusion_nat ι h
    rw [lift_app ι lm e]
    exact old_subset ι (bd _ e)
  obtain ⟨k,r,h,q,z⟩ := minimumCopied (actual_inclusion_original_tree ι orig lm tr) w y
    m b ((ι.mem _ _).mpr nonempty) pos
  obtain ⟨e,t,rfl⟩ := (ι.members _ _).mp h
  refine ⟨e,r,t,q,?_⟩
  intro j f v a u
  exact minimumDoesNotDrop orig tr lm q (fun _ h => sub _ (region _ h)) t
    (closed _ _ t v a) a u b z


end IU13B2.Dyadic.InternalTree.Loom
