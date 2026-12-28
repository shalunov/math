import IU11121RowsGenericMatrix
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

theorem mass_grid (P : Data V J Z b c g μ)
    (pos : IU11121.Positive V.toSets b μ A) (n : Iℕ V) :
    ∃ m : Iℕ V, 0 < m ∧ n < cost V μ A m := by
  by_contra no
  apply pos.2
  apply empty_bound (V:=V)
  apply reflect_sub (P.cut pos.1) (zero_cut V) n
  intro m hm
  rw [idx_zero V hm (zero_cut V),zero_add]
  exact le_of_not_gt fun lt => no ⟨m,hm,lt⟩

def ProductClosed (V : ZFCModel.{0}) (Z c S : V.obj) :=
  ∃ O, Opens V c O ∧ Diff V.toSets Z O S

theorem compact_part (P : Data V J Z b c g μ)
    (pos : IU11121.Positive V.toSets b μ A) :
    ∃ S, ProductClosed V Z c S ∧ V.sub S A ∧ IU11121.Positive V.toSets b μ S := by
  obtain ⟨m,hm,big⟩ := mass_grid P pos 5
  have mz := P.alg.2.1.2.1
  obtain ⟨B,df⟩ := difference V.laws Z A
  have mb := P.diff mz pos.1 df
  obtain ⟨O,op,bo,small⟩ := P.open_bound mb hm
  obtain ⟨S,ds⟩ := difference V.laws Z O
  have mo := P.open_event op
  have ms := P.diff mz mo ds
  refine ⟨S,⟨O,op,ds⟩,?_,ms,?_⟩
  · intro x mx
    obtain ⟨zx,no⟩ := (ds _).mp mx
    exact Classical.byContradiction fun n => no (bo _ ((df _).mpr ⟨zx,n⟩))
  intro eq
  have nul : cost V μ S m = 0 := by unfold cost; rw [eq]; exact idx_zero V hm (zero_cut V)
  have ub := (P.partition_cost mz mo (P.sub mo) ds hm).2
  have lb := (P.partition_cost mz pos.1 (P.sub pos.1) df hm).1
  rw [nul,add_zero] at ub
  have le : cost V μ A m + cost V μ B m ≤ 5 + cost V μ B m := by
    calc
      _ ≤ cost V μ Z m + 1 := lb
      _ ≤ cost V μ O m + 2 + 1 := add_le_add_left ub _
      _ ≤ cost V μ B m + (1+1) + 2 + 1 := add_le_add_left (add_le_add_left small _) _
      _ = _ := by ring
  exact big.not_ge (le_of_add_le_add_right le)

def MoreInside (V : ZFCModel.{0}) (μ A D : V.obj) :=
  ∃ s t, Intersection V.toSets D A s ∧ Diff V.toSets D A t ∧
    ¬ V.sub (V.app μ s) (V.app μ t)

theorem field_more (P : Data V J Z b c g μ)
    (pos : IU11121.Positive V.toSets b μ A) : ∃ D, V.mem D c ∧ MoreInside V μ A D := by
  obtain ⟨m,hm,big⟩ := mass_grid P pos 8
  have neq := ((ProductSpace.N.nonneg _).trans_lt big).ne'
  have mem := (below_grid (P.cut pos.1) hm).resolve_left neq
  obtain ⟨D₀,t,md,hit,dt,small⟩ := P.approx_field pos.1 mem hm
  obtain ⟨s,ds⟩ := intersection V.laws D₀ A
  refine ⟨D₀,md,s,t,ds,dt,?_⟩
  intro le
  have ms := P.cap (P.field md) pos.1 ds
  have mt := P.diff (P.field md) pos.1 dt
  have add := P.additive ms mt (fun x l h => ((dt _).mp h).2 ((ds _).mp l).2) (pieces_union ds dt)
  have bound := (sum_grid (P.cut ms) (P.cut mt) (P.cut (P.field md)) add hm).2
  have lo := idx_mono (P.cut ms) (P.cut mt) hm le
  apply big.not_ge
  calc
    _ ≤ cost V μ D₀ m := below_max (P.cut (P.field md)) hm hit
    _ ≤ cost V μ s m + cost V μ t m + 2 := bound
    _ ≤ ((1+1)+1) + ((1+1)+1) + 2 := add_le_add_left (add_le_add (lo.trans small) small) _
    _ = _ := by ring

end
end IU11121.Spectra.FreshRows
