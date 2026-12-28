import FoldFilter1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Fold
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Cyclic
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}
variable {B' : Sparse.Sum G I}
variable {R' : Presentation V B'.H.carrier} {u : V.obj → Point B'.H}
variable {c' : Cover Q' Z A} {op' : Operator B'}

variable (c' : Cover Q' Z A) (B' : Sparse.Sum G I)

theorem added (E j t i) :
    listed c' (V.adjoin E j) t i ↔ listed c' E t i ∨ c'.val j t = i := by
  unfold listed
  constructor
  · rintro ⟨k,b,h⟩
    rcases (V.adjoin_iff _ _ _).mp b with a|rfl
    · exact .inl ⟨_,a,h⟩
    exact .inr h
  rintro (⟨k,b,h⟩|e)
  · exact ⟨_,(V.adjoin_iff _ _ _).mpr (.inl b),h⟩
  exact ⟨_,(V.adjoin_iff _ _ _).mpr (.inr rfl),e⟩

theorem duplicate (x : Point B'.H) (a : listed c' E t (c'.val j t)) :
    partialSum c' B' (V.adjoin E j) t x = partialSum c' B' E t x := by
  apply B'.ext
  intro i b
  rw [partial_get _ _ _ _ _ b,partial_get _ _ _ _ _ b,added,or_iff_left_of_imp (fun e => e ▸ a)]

theorem fresh (x : Point B'.H) (a : ¬listed c' E t (c'.val j t)) :
    partialSum c' B' (V.adjoin E j) t x = partialSum c' B' E t x *
      B'.atom (c'.val j t) (B'.get x (c'.val j t)) := by
  apply B'.ext
  intro i b
  rw [B'.times b,partial_get _ _ _ _ _ b,partial_get _ _ _ _ _ b,B'.at_atom _ _ b,added]
  by_cases e : i = c'.val j t
  · subst i
    simp only [or_true,ite_true,ite_eq_right a,one_mul]
  rw [ite_eq_right e,or_iff_left (Ne.symm e),mul_one]

theorem none (x : Point B'.H) (t) : partialSum c' B' V.empty t x = 1 := by
  apply B'.ext
  intro i b
  rw [partial_get _ _ _ _ _ b,B'.one b]
  exact ite_eq_right (fun ⟨_,e,_⟩ => V.laws.empty_spec _ e)

theorem all (x : Point B'.H)
    (h : ∀ i, V.mem i (support V I G.id x.v) → listed c' E t i) :
    partialSum c' B' E t x = x := by
  apply B'.ext
  intro i b
  rw [partial_get _ _ _ _ _ b]
  split
  · rfl
  rename_i n
  exact (ext _ _ (fun _ a => a) b (mt (h i) n)).symm
end Fold
end Interval
end IU1636.Relative
