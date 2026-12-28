import IU11121RowsAlignedRun
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

theorem aligned_names (P : Presentation O) (g₀ : Generic O G₀) {Φ N car : g₀.Domain}
    (sc : Scale (extension P g₀).toSets Φ N)
    (mf : V.Map f V.omega A)
    (steps : ∀ a b : Iℕ V, a ≤ b → Aligned (extension P g₀) κ Φ N car
      (g₀.name (V.app f a.val)) (g₀.name (V.app f b.val))
      (check P g₀ a.val) (check P g₀ b.val)) :
    ∃ q, InternalTree.Condition (extension P g₀).toSets κ Φ N q ∧
      ∀ i : Iℕ V, Guarded (extension P g₀) q (g₀.name (V.app f i.val)) (check P g₀ i.val) := by
  let W := extension P g₀
  let j := check P g₀
  have bc := ground_change P g₀
  obtain ⟨y,r,my,ev⟩ := evaluate_sequence P g₀ mf
  rw [bc.omega] at my
  have aligns (a b : Iℕ W) (le : a ≤ b) : Aligned W κ Φ N car
      (W.app y a.val) (W.app y b.val) a.val b.val := by
    obtain ⟨m,mm,ea⟩ := bc.naturals a.num
    obtain ⟨n,mn,eb⟩ := bc.naturals b.num
    have s := ProductSpace.N.sub.mp le
    rw [← ea,← eb] at s ⊢
    rw [ev m mm,ev n mn]
    exact steps ⟨m,mm⟩ ⟨n,mn⟩ (ProductSpace.N.sub.mpr ((bc.sub _ _).mp s))
  obtain ⟨q,cq,all⟩ := aligned_bound (normalized P g₀) sc my aligns
  refine ⟨q,cq,?_⟩
  intro i
  rw [← ev _ i.num]
  exact all ⟨j i.val,(bc.nat _).mpr i.num⟩

def FollowCoordinate (d : MeasuredIteration V Z J) (book : ScaleBook d)
    (f i : V.obj) (mi : V.mem i J) (α : Iℕ V) :=
  (∀ a : Iℕ V, Dom V.toSets (V.app f (α+a).val) i) ∧
  ∀ x y, V.atPair book.scales i (V.ordered x y) →
    ∀ a b : Iℕ V, a ≤ b →
      ∀ u, Forcing.Prefix V.toSets (V.app f (α+b).val) i u →
        ∀ G (g : Generic (d.stages i).forcing G), u ∈ G →
          let P := book.table.code i mi
          Aligned (extension P g) (Forcing.kind V.toSets Z i)
            (g.name x) (g.name y) (g.name (d.stages i).carrier)
            (g.name (V.app (V.app f (α+a).val) i)) (g.name (V.app (V.app f (α+b).val) i))
            (check P g a.val) (check P g b.val)

def IterationRun (d : MeasuredIteration V Z J) (book : ScaleBook d) (f : V.obj) :=
  (∃ X, V.Map f V.omega X) ∧
    (∀ a : Iℕ V, d.order.valid (V.app f a.val)) ∧
    (∀ a b : Iℕ V, a ≤ b → Forcing.Refines d.order (V.app f b.val) (V.app f a.val)) ∧
    ∀ i (mi : V.mem i J), (∃ a : Iℕ V, Dom V.toSets (V.app f a.val) i) →
      ∃ α, FollowCoordinate d book f i mi α

end
end IU11121.Spectra.FreshRows
