import LabelledTests1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Labelled
open Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}
variable {lie : Bool} {G': Space s}

theorem allow_zero (a : V.sub U P.X) (R' : Free P) (Q : Space s)
    (g : Linear Q Q (V.ev r)) (lie : Bool) (i j : V.obj) :
    Allows R' Q U r lie i j Q.O Q.O := by
  refine ⟨Q.zero,g.zero,?_,?_,fun _ => ⟨Q.right Q.zero,fun _ => rfl⟩⟩
  · intro z h i j k l
    rw [Free.wt,Free.wt,Q.sz (typed R'.D.basis (R'.slot_mem k l) (a _ h)),
      Q.sz (typed R'.D.basis (R'.slot_mem l k) (a _ h)),Q.right Q.zero]
  intro _ z h i k
  rw [Free.wt,Q.sz (typed R'.D.basis (R'.slot_mem k k) (a _ h))]

theorem passes (a : V.sub U P.X) (R' : Free P) (Q : Space s) (g : Linear Q Q (V.ev r))
    (lie : Bool) (γ : V.obj → V.obj → V.obj) (i j : V.obj) :
    Allows R' Q U r lie i j (guarded R' Q U r lie γ i j) (guarded R' Q U r lie γ j i) := by
  unfold guarded
  by_cases h : Allows R' Q U r lie i j (γ i j) (γ j i) ∧ Allows R' Q U r lie j i (γ j i) (γ i j)
  · rw [ite_eq_left h,ite_eq_left h.symm]
    exact h.1
  rw [ite_eq_right h,ite_eq_right (fun k => h k.symm)]
  exact allow_zero a R' Q g lie i j

def Alternates (Q : Space s) (γ : V.obj → V.obj → V.obj) :=
  ∀ ⦃x⦄, V.mem x Q.X → γ x x = Q.O

structure Legal (Q : Space s) (L E : V.obj) (lie : Bool) (γ : V.obj → V.obj → V.obj) : Prop
    extends TripleFree Q γ where
  alt : lie = true → Alternates Q γ
  models : Free.Models Q L E γ

theorem Legal.anti (h : Legal Q L E lie γ) (e : lie = true) (a : V.mem x Q.X) (b : V.mem y Q.X) :
    Q.plus (γ x y) (γ y x) = Q.O := by
  have v := h.alt e (Q.add a b)
  rw [(h.left (Q.add a b)).add a b,(h.right a).add a b,(h.right b).add a b,h.alt e a,h.alt e b,
    Q.left ((h.right a).into b),Q.right ((h.right b).into a)] at v
  exact v

theorem anti_of_basis (m : Basis Q I J f) (d : Bilinear Q Q Q γ)
    (z : ∀ i, V.mem i J → γ (V.ev f i) (V.ev f i) = Q.O)
    (a : ∀ i j, V.mem i J → V.mem j J →
      Q.plus (γ (V.ev f i) (V.ev f j)) (γ (V.ev f j) (V.ev f i)) = Q.O) : Alternates Q γ := by
  have h := polar_all m d s.one (fun _ i => (Q.unit ((d.right (m.mem i)).into (m.mem i))).trans (z _ i))
    (blend_all m d s.one s.one (by
      intro i j u v
      rw [Blend,Q.unit ((d.right (m.mem u)).into (m.mem v)),Q.unit ((d.right (m.mem v)).into (m.mem u))]
      exact a _ _ u v))
  exact fun _ e => (Q.unit ((d.right e).into e)).symm.trans (h e)

end Labelled
end Interval
end IU1636.Relative
