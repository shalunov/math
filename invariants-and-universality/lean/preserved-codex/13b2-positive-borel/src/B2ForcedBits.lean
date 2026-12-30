import B2UniformGap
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

def wantsBit (M : Presentation O) (a i p : V.obj) :=
  ∃ u, Checked V M.carrier i u ∧ Belongs V M.edges p u a

def possibleBits (M : Presentation O) (a p x : V.obj) :=
  ∀ i, V.mem i x ↔ V.mem i V.omega ∧
    ∃ q, IU11121.Forcing.Refines O q p ∧ wantsBit M a i q

theorem possibleBits.make (M : Presentation O) (a p : V.obj) :
    ∃ x, possibleBits M a p x := by
  obtain ⟨x,h⟩ := V.cut V.omega (push M.carrier (push M.edges (push a (V.env p))))
    (fun s => ∃ q, V.atPair (s 2) q (s 4) ∧
      ∃ u, Checked V (s 1) (s 0) u ∧ Belongs V (s 2) q u (s 3))
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.both
      · apply ZFCModel.D.atPair
      apply ZFCModel.D.some
      exact (dChecked _ _ _ _).both (dBelongs _ _ _ _ _))
  refine ⟨x,fun i => (h i).trans (and_congr Iff.rfl (exists_congr fun q => ?_))⟩
  exact and_congr (M.edge q p) Iff.rfl

theorem wantsBit.read (M : Presentation O) (g : Generic O S) (a i : V.obj) :
    g.mem (check M g i) (g.name a) ↔ ∃ p ∈ S, wantsBit M a i p := by
  have read (u) (k : Checked V M.carrier i u) :
      g.mem (check M g i) (g.name a) ↔ ∃ p ∈ S, Belongs V M.edges p u a := by
    rw [check_eq M g k]
    exact satisfaction M g (.mem 0 1) (push u (V.env a))
  constructor
  · intro h
    obtain ⟨u,k⟩ := labels_total V M.carrier i
    obtain ⟨p,j,r⟩ := (read u k).mp h
    exact ⟨p,j,u,k,r⟩
  rintro ⟨p,j,u,k,r⟩
  exact (read u k).mpr ⟨p,j,r⟩

theorem wantsBit.down (h : wantsBit M a i x) (r : IU11121.Forcing.Refines O y x) :
    wantsBit M a i y := by
  obtain ⟨u,k,b⟩ := h
  let s := push u (V.env a)
  have m := (interpret_iff M (.mem 0 1) s r.2.1).mp b
  exact ⟨u,k,(interpret_iff M (.mem 0 1) s r.1).mpr (IU11121.Forcing.monotone _ _ _ m r)⟩

end IU13B2.Dyadic.InternalTree.Loom
