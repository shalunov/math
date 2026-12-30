import B2AxisReturn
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}

theorem tape_image (ι : Inclusion V N₀) (w : V.Map W n ξ) (m : V.Map f n κ) :
    symbolTape N₀ (ι.j D) (ι.j W) (ι.j f) ↔ symbolTape V D W f := by
  constructor
  · intro h i u v p q
    exact (ι.graph _ _ _).mp (h _ _ _ ((ι.graph _ _ _).mpr p) ((ι.graph _ _ _).mpr q))
  intro h i u v p q
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι w) p).1
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι w) p).2
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) q).2
  exact (ι.graph _ _ _).mpr (h _ _ _ ((ι.graph _ _ _).mp p) ((ι.graph _ _ _).mp q))

theorem well_image (ι : Inclusion V N₀) (m : V.Map f n κ) :
    wellWindow N₀ (ι.j π) (ι.j x) (ι.j f) (ι.j n) ↔ wellWindow V π x f n := by
  constructor
  · intro h i j u v k p q t r l
    exact (ι.mem _ _).mp (h _ _ _ _ _ ((ι.graph _ _ _).mpr p) ((ι.graph _ _ _).mpr q)
      ((ι.mem _ _).mpr t) ((rank_address ι).mpr r) ((ι.mem _ _).mpr l))
  intro h i j u v k p q t r l
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) p).1
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) p).2
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) q).1
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) q).2
  obtain ⟨_,s,rfl⟩ := (ι.members _ _).mp t
  exact (ι.mem _ _).mpr (h _ _ _ _ _ ((ι.graph _ _ _).mp p) ((ι.graph _ _ _).mp q)
    s ((rank_address ι).mp r) ((ι.mem _ _).mp l))

theorem stream_image (ι : Inclusion V N₀) (m : V.Map f n κ) :
    streamWindow N₀ (ι.j π) (ι.j x) (ι.j f) (ι.j n) ↔ streamWindow V π x f n := by
  have a (i j) : rightAfter N₀ (ι.j i) (ι.j j) ↔ rightAfter V i j := by
    rw [rightAfter.iff,rightAfter.iff,← ι.succ]
    exact ⟨ι.inj _ _,congrArg ι.j⟩
  constructor
  · intro h i j u v k p q t r l
    exact (ι.mem _ _).mp (h _ _ _ _ _ ((ι.graph _ _ _).mpr p) ((ι.graph _ _ _).mpr q)
      ((ι.mem _ _).mpr t) ((a i j).mpr r) ((rank_address ι).mpr l))
  intro h i j u v k p q t r l
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) p).1
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) p).2
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) q).1
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) q).2
  obtain ⟨_,s,rfl⟩ := (ι.members _ _).mp t
  exact (ι.mem _ _).mpr (h _ _ _ _ _ ((ι.graph _ _ _).mp p) ((ι.graph _ _ _).mp q)
    s ((a _ _).mp r) ((rank_address ι).mp l))

theorem verticalStamp.image (ι : Inclusion V N₀) :
    verticalStamp N₀ (ι.j T) N₀.empty (ι.j n) (ι.j b) (ι.j H) ↔ verticalStamp V T V.empty n b H := by
  rw [verticalStamp.eq,verticalStamp.eq,← ι.zero,← rank_tag,ι.mem]

end IU13B2.Dyadic.InternalTree.Loom
