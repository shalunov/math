import B2BoundedMarkBlock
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

variable (a : Inaccessible V κ) (v : levels V κ H)
local notation "W₀" => rankModel a v

theorem rank_mark_block (l : omegaOneGood V κ) (B γ : (W₀).obj)
    (o : (W₀).Ordinal γ) (h : (W₀).sub B γ) :
    ∃ X J f, boundedMarkBlock V κ B.val γ.val X J f ∧
      V.sub X (V.app H κ) ∧
      (∀ x : (W₀).obj, sharpLiteralConstructible W₀ ((W₀).adjoin B γ) x ↔ V.mem x.val X) ∧
      (∀ s : Nat → (W₀).obj, ∀ φ, sharpSat W₀ ((W₀).adjoin B γ) s φ ↔
        sharpClassSat V.mem (fun z => V.mem z X) (fun i => (s i).val) φ) ∧
      ∀ ν D, V.Ordinal ν → V.sub D ν → V.AtMost D V.omega →
        ∃ g, V.Map g D J ∧ V.InjOn g D ∧
          ∀ x y, V.mem x D → V.mem y D → (V.mem (V.app g x) (V.app g y) ↔ V.mem x y) := by
  have m := (RankSets.ordinal_iff a v γ).mp o
  have w := ordinal_in_actual_rank a.1.1 v (at_top _ _) m γ.property
  obtain ⟨X,J,f,u⟩ := l.bounded a w ((RankSets.sub_iff a v B γ).mp h)
  let D := (W₀).adjoin B γ
  have e : D.val = V.adjoin B.val γ.val := rfl
  have z := u.good.level
  rw [←e] at z
  exact ⟨X,J,f,u,cutoff_within a v D X z,
    fun x => sharp_actual_rank_constructible_is_ambient_limit a v D x X z,
    cutoff_truth a v D X z,fun _ _ k b c => u.length.embed k b c⟩


end IU13B2.Dyadic.InternalTree.Loom
