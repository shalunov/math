import FirstJump.Internal.Shifted.Raise
import FirstJump.Transfer.Internal
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


variable {F : Real M → M.obj}

/-- A common test cannot live at a fixed degree. Use the pointwise
inclusion provided by the internal transfer theorem. -/
theorem strict_at (p : TLe X Y) (q : Minima.Internal.CommonTest X Y) : ¬TLe Y X := by
  intro v
  obtain ⟨m,r⟩ := Minima.Internal.exists_randomMinimum X
  obtain ⟨U,W,⟨f,t,d⟩,_,w,l⟩ := Transfer.Internal.transfer p q r
  obtain ⟨n,h⟩ := r.1 f U (Computes.trans v t) d
    (subset_budget w (fun j => (l j).2))
  exact h (l n).1

theorem transfer_cofinal (u : OnCone (Minima.Internal.At F TLe))
    (c : Minima.Internal.Cofinal (Minima.Internal.At F Minima.Internal.CommonTest)) :
    Cofinal (fun x => F x ≠ degree x) ∧
    Minima.Internal.Cofinal (Minima.Internal.At F ForMinimum) := by
  obtain ⟨b,q⟩ := u
  have h (a : Real M) : ∃ y, TLe a y ∧ F y ≠ degree y ∧ Minima.Internal.At F ForMinimum y := by
    obtain ⟨y,g,r,d,t⟩ := c (join a b)
    obtain ⟨x,s,l⟩ := q y ((join_r _ _).trans g)
    have p := l.trans ((degree_eq _ _).mp (s.symm.trans d)).1
    refine ⟨y,(join_l _ _).trans g,?_,r,d,(Transfer.Internal.commonTest_iff p).mp t⟩
    exact fun e => strict_at p t ((degree_eq _ _).mp (d.symm.trans e)).1
  constructor
  · intro a
    obtain ⟨y,p,l,_⟩ := h a
    exact ⟨y,p,l⟩
  intro a
  obtain ⟨y,p,_,l⟩ := h a
  exact ⟨y,p,l⟩

theorem iv_raises (ad : AD M) (f : DegreeMap F)
    (u : OnCone (Minima.Internal.At F TLe))
    (c : Minima.Internal.Cofinal (Minima.Internal.At F Minima.Internal.CommonTest)) :
    OnCone (Raises F) :=
  strict_cone ad f u (transfer_cofinal u c).1

theorem iv_condition (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (u : OnCone (Minima.Internal.At F TLe))
    (c : Minima.Internal.Cofinal (Minima.Internal.At F Minima.Internal.CommonTest)) :
    OnCone (fun b => ∀ B, Coordinates B → ∃ m, Common b B m ∧
      AE (fun t => ∀ r, F (present b B t) = degree r → ∃ d, ConditionP b B m t r d)) :=
  condition_transfer ad dc f (iv_raises ad f u c) (transfer_cofinal u c).2

/-- The shifted selection starting at condition (iv), including the
majorant family, the actual event tape and Coding's grid. -/
theorem iv (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (u : OnCone (Minima.Internal.At F TLe))
    (c : Minima.Internal.Cofinal (Minima.Internal.At F Minima.Internal.CommonTest)) :
    ∃ E d v β C τ μ, Selection F E d v β C τ μ :=
  select_majorants ad dc f (iv_raises ad f u c) (transfer_cofinal u c).2

theorem iv_graph (ad : AD M) (dc : DC M) {H : M.obj}
    (f : MapsDegrees M H) (u : OnCone (Minima.Internal.At (pull M H) TLe))
    (c : Minima.Internal.Cofinal (Minima.Internal.At (pull M H) Minima.Internal.CommonTest)) :
    ∃ E d v β C τ μ, Selection (pull M H) E d v β C τ μ :=
  iv ad dc (pull_degree f) u c

end FirstJump.Internal.Shifted
