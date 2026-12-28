import IU11121RowsBuiltTail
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

variable {R : V.obj} {st : Forcing.Stage V.toSets}

theorem before_cut (a : Forcing.Prefix V.toSets s j u) (b : Forcing.Prefix V.toSets q j u)
    (kj : V.mem k j) (x : V.obj) : V.atPair s k x ↔ V.atPair q k x :=
  ⟨fun h => ((prefix_at b).mp ((prefix_at a).mpr ⟨h,kj⟩)).1,
    fun h => ((prefix_at a).mp ((prefix_at b).mpr ⟨h,kj⟩)).1⟩

theorem common_prefix (a : Forcing.Prefix V.toSets s j u) (b : Forcing.Prefix V.toSets q j u)
    (sub : V.sub k j) (c : Forcing.Prefix V.toSets s k v) : Forcing.Prefix V.toSets q k v :=
  prefix_cut b (same_prefix a sub c) sub

theorem tail_valid [Countable V.obj] (d : MeasuredIteration V Z J) (mj : V.mem j J)
    (qp : Forcing.Refines d.order q p)
    (ss : Supported V J s) (a : Forcing.Prefix V.toSets s j u) (b : Forcing.Prefix V.toSets q j u)
    (tail : BuiltTail d E j f p B s) (mw : V.mem w B) (wp : Forcing.Refines d.order w p) :
    Forcing.Refines d.order s p := by
  have hp := qp.2.1
  have sq : Supported V J q := qp.1.1.1
  have dom (k) (dk : Dom V.toSets p k) : Dom V.toSets s k := by
    by_cases h : V.mem k j
    · exact ⟨_,(before_cut a b h _).mpr (sq.at (qp.2.2.1 _ dk))⟩
    exact tail.1 _ mw _ h (wp.2.2.1 _ dk)
  refine refine_by_actions hp ss dom ⟨?_,?_⟩ ?_
  · intro k x m
    by_cases h : V.mem k j
    · exact qp.1.2 _ _ ((before_cut a b h _).mp m)
    rw [← ss.eval m]
    exact (tail_spec d (ss.dom ⟨_,m⟩) hp (tail.2 _ h ⟨_,m⟩)).1
  · intro l ml H S c e a₀ b₀ row k x kl m
    by_cases h : V.mem k j
    · exact (condition_bounds qp.1).2 _ ml _ _ _ _ _ _ row _ _ kl ((before_cut a b h _).mp m)
    rw [← ss.eval m]
    exact (tail_spec d (ss.dom ⟨_,m⟩) hp (tail.2 _ h ⟨_,m⟩)).2.1 _ ml kl _ _ _ _ _ _ row
  intro k mk v t pv pt vt
  by_cases h : V.mem k j
  · have pr := common_prefix a b ((ord_mem d.ord mj).1 _ h) pv
    have eq (m : Dom V.toSets s k) := (sq.eval ((before_cut a b h _).mp (ss.at m))).symm
    constructor
    · intro m
      rw [eq m]
      exact (valid_prefix qp.1.1 mk pr).2 ⟨_,(before_cut a b h _).mp (ss.at m)⟩
    intro m
    rw [eq (dom _ m)]
    exact (qp.2.2.2 _ mk _ _ pr pt).2 m
  have allow (m : Dom V.toSets s k) (G) (g : Generic (d.stages k).forcing G) (vg : v ∈ G) :=
    (tail_spec d mk hp (tail.2 _ h m)).2.2.1 t pt G g (g.weaker _ vg _ vt)
  exact ⟨fun m _ g z => (allow m _ g z).1,fun m _ g z => (allow (dom _ m) _ g z).2 m⟩

end
end IU11121.Spectra.FreshRows
