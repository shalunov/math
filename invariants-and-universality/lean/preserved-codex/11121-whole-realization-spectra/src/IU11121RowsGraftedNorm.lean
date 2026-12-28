import IU11121RowsGraftedTree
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

def TailNorm (V : ZFCModel.{0}) (U q m l : V.obj) :=
  ∀ s k n g P, V.mem s U → InternalTree.Cell V.toSets q s k n g P → V.sub l k → V.sub m n

theorem dTailNorm (std : StandardApp V) (U q m l : Nat) :
    V.D (fun z => TailNorm V (z U) (z q) (z m) (z l)) := by
  unfold TailNorm
  solveTree11121 std

theorem uniform_tail (std : StandardApp V) (fa : FiniteSet V A)
    (norm : ∀ v, V.mem v A → Norms V.toSets (V.app τ v) (V.app π v)) (m : Iℕ V) :
    ∃ l : Iℕ V, ∀ v, V.mem v A → TailNorm V (V.app τ v) (V.app π v) m.val l.val := by
  obtain ⟨r,rr⟩ := V.relate A V.omega (push τ (push π (V.env m.val)))
    (fun z => ∃ U q, U = V.app (z 2) (z 0) ∧ q = V.app (z 3) (z 0) ∧ TailNorm V U q (z 4) (z 1))
    (by repeat' first | apply dTailNorm std | apply D.some | apply D.both | apply lifteq | apply tIndex | apply tApp std)
  obtain ⟨f,mf,ev⟩ := select rr (by
    intro v mv
    obtain ⟨l,ml,h⟩ := norm _ mv _ m.num
    exact ⟨l,ml,_,_,rfl,rfl,h⟩)
  obtain ⟨j,bj⟩ := numeric_image_bound fa mf
  refine ⟨j,?_⟩
  intro v mv
  obtain ⟨U,q,rfl,rfl,tail⟩ := ev _ mv
  intro s k n g P ms cell le
  exact tail _ _ _ _ _ ms cell (join_sub (V:=V) ((ord_mem V.omega_ord j.num).1 _ (bj _ mv)) le)

theorem grafted_norm (std : StandardApp V) (nd : Node V.toSets κ N s k)
    (tq : InternalTree.Tree V.toSets κ Φ N q U s)
    (fu : ForkUnion V s A τ U) (fa : FiniteSet V A)
    (sl : ∀ v, V.mem v A → RootSlice V U q v (V.app τ v) (V.app π v))
    (norm : ∀ v, V.mem v A → Norms V.toSets (V.app τ v) (V.app π v)) :
    Norms V.toSets U q := by
  intro m mm
  obtain ⟨l,h⟩ := uniform_tail std fa norm ⟨m,mm⟩
  let b := upto V k
  refine ⟨_,(l+b).num,?_⟩
  intro x j n g P mx cell le
  rcases (fu x).mp mx with rfl|⟨v,mv,xv⟩
  · have e := node_level nd (cell_data tq mx cell).1
    subst j
    have lt : V.mem k (l+b).val := ProductSpace.N.sub.mp
      (le_add_of_nonneg_left (a:=b) (ProductSpace.N.nonneg l)) _ (upto_mem nd.1)
    have bad := le k lt
    exact (lt_irrefl (number V k) (ProductSpace.N.lt.mpr (by rw [num_recover nd.1];exact bad))).elim
  exact h v mv _ _ _ _ _ xv ((slice_cell (sl _ mv) xv).mpr cell) (join_sub (V:=V)
    (ProductSpace.N.sub.mp (le_add_of_nonneg_right (a:=l) (ProductSpace.N.nonneg b))) le)

end
end IU11121.Spectra.FreshRows
