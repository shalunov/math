import B2CopiedMinimum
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

theorem squareAtRetained
    (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U)
    (r : CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j i) s₀)
    (iw : V.mem i V.omega) (jw : V.mem j V.omega)
    (ij : V.atPair I i j) (f₀ : StageArrow V J i j f)
    (step : NominalOldStep ι (V.app L i) (V.app L j) f Q₀ s₀) :
    ∃ c, CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j j) c ∧
      ∀ x, N₀.mem x (ι.j (V.app L i)) → N₀.app c (N₀.app (ι.j f) x) = N₀.app s₀ x := by
  have a := r.2.2.1.1
  rw [lift_app ι lm iw] at a
  obtain ⟨c,el,b⟩ := actual_aligned_anchor ι (orig.ranks _ iw) (orig.ranks _ jw)
    (orig.admissible _ _ _ iw jw (.inr ij) f₀).1 a step
  refine ⟨c,?_,b⟩
  rw [←lift_app ι lm jw] at el
  rw [←lift_app ι lm iw] at b
  have ar : StageArrow N₀ (ι.j J) (ι.j i) (ι.j j) (ι.j f) := by
    obtain ⟨_,rfl,u⟩ := f₀
    exact ⟨_,ι.ordered _ _,(ι.graph _ _ _).mpr u⟩
  exact actual_copy_next (actual_inclusion_original_tree ι orig lm tr) (lifted_trans ι tr) r
    ((rank_nat ι).mpr jw) ((ι.graph _ _ _).mpr ij) ar el b

theorem minimumDoesNotDrop
    (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U)
    (r : CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j i) s₀)
    (sub : V.sub B V.omega) (ib : V.mem i B) (jb : V.mem j B)
    (ij : V.atPair I i j) (f₀ : StageArrow V J i j f)
    (b : ∀ t, N₀.mem t (ι.j B) → N₀.mem (N₀.app p₁ t) (N₀.app (ι.j L) t))
    (u : ∀ t c, N₀.mem t (ι.j B) → CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ t c →
      ¬ N₀.mem (N₀.app c (N₀.app p₁ t)) (N₀.app s₀ (N₀.app p₁ (ι.j i))))
    (step : NominalOldStep ι (V.app L i) (V.app L j) f Q₀ s₀) :
    ¬ N₀.mem (N₀.app p₁ (ι.j j)) (N₀.app (ι.j f) (N₀.app p₁ (ι.j i))) := by
  have xi := b _ ((ι.mem _ _).mpr ib)
  have xj := b _ ((ι.mem _ _).mpr jb)
  have iw := sub _ ib
  have jw := sub _ jb
  obtain ⟨c,p,a⟩ := squareAtRetained orig tr lm r iw jw ij f₀ step
  rw [lift_app ι lm iw] at xi
  have h := ((lift_map ι (orig.admissible _ _ _ iw jw (.inr ij) f₀).1).2 _ xi).1
  rw [←lift_app ι lm jw] at h
  intro s
  have e := (p.2.2.1.mem_iff xj h).mpr s
  rw [a _ xi] at e
  exact u _ _ ((ι.mem _ _).mpr jb) p e


end IU13B2.Dyadic.InternalTree.Loom
