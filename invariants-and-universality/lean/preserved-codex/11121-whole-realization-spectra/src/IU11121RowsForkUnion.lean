import IU11121RowsForkDomain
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

def ForkUnion (V : ZFCModel.{0}) (s A τ U : V.obj) :=
  ∀ x, V.mem x U ↔ x=s ∨ ∃ v, V.mem v A ∧ V.mem x (V.app τ v)

def BranchTrees (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N A π τ : V.obj) :=
  ∀ v, V.mem v A → InternalTree.Tree V.toSets κ Φ N (V.app π v) (V.app τ v) v

theorem branch_node (br : BranchTrees V κ Φ N A π τ) (mv : V.mem v A)
    (mx : V.mem x (V.app τ v)) : ∃ i, Node V.toSets κ N x i := by
  obtain ⟨_,_,j,_,_,_,_,nd,_⟩ := (br _ mv).2.2 _ mx
  exact ⟨j,nd⟩

theorem fork_union (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (nd : Node V.toSets κ N s k) (br : BranchTrees V κ Φ N A π τ) :
    ∃ U, ForkUnion V s A τ U := by
  obtain ⟨H,all⟩ := all_nodes std κ sc
  obtain ⟨U,rd⟩ := V.cut H (push s (push A (V.env τ)))
    (fun z => z 0 = z 1 ∨ ∃ v, V.mem v (z 2) ∧ V.mem (z 0) (V.app (z 3) v))
    (by solveTree11121 std)
  refine ⟨U,fun x => (rd x).trans ⟨And.right,fun t => ⟨(all _).mpr ?_,t⟩⟩⟩
  rcases t with rfl|⟨v,mv,mx⟩
  · exact ⟨k,nd⟩
  exact branch_node br mv mx

theorem fork_root_out (sc : Scale V.toSets Φ N) (nd : Node V.toSets κ N s k)
    (fd : ForkDomain V κ N T s k Q A) (br : BranchTrees V κ Φ N A π τ)
    (mv : V.mem v A) : ¬V.mem s (V.app τ v) :=
  fun ms => child_strict sc nd ((fd _).mp mv).1 (((br _ mv).2.2 _ ms).1)

theorem fork_membership (sc : Scale V.toSets Φ N) (nd : Node V.toSets κ N s k)
    (fd : ForkDomain V κ N T s k Q A) (br : BranchTrees V κ Φ N A π τ)
    (fu : ForkUnion V s A τ U) (mv : V.mem v A) (x : V.obj) :
    V.mem x (V.app τ v) ↔ V.mem x U ∧ V.sub v x := by
  refine ⟨fun mx => ⟨(fu _).mpr (.inr ⟨v,mv,mx⟩),((br _ mv).2.2 _ mx).1⟩,?_⟩
  rintro ⟨mx,vx⟩
  rcases (fu _).mp mx with rfl|⟨w,mw,xw⟩
  · exact (child_strict sc nd ((fd _).mp mv).1 vx).elim
  obtain ⟨_,nx⟩ := branch_node br mw xw
  have e := fork_separate sc ((fd _).mp mv).1 ((fd _).mp mw).1 nx vx ((br _ mw).2.2 _ xw).1
  exact e.symm ▸ xw

theorem fork_function (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (nd : Node V.toSets κ N s k) (fd : ForkDomain V κ N T s k Q A)
    (br : BranchTrees V κ Φ N A π τ) (fu : ForkUnion V s A τ U)
    (mb : V.mem b C) (part : ∀ v, V.mem v A → ∀ x, V.mem x (V.app τ v) →
      V.mem (V.app (V.app σ v) x) C) :
    ∃ f, V.Map f U C ∧ V.app f s = b ∧
      ∀ v, V.mem v A → RootSlice V U f v (V.app τ v) (V.app σ v) := by
  obtain ⟨R,rr⟩ := V.relate U C (push s (push b (push A (push τ (V.env σ)))))
    (fun z => (z 0 = z 2 → z 1 = z 3) ∧ ∀ v, V.mem v (z 4) → V.mem (z 0) (V.app (z 5) v) →
      z 1 = V.app (V.app (z 6) v) (z 0)) (by solveTree11121 std)
  obtain ⟨f,mf,ev⟩ := select rr (by
    intro x mx
    rcases (fu _).mp mx with rfl|⟨v,mv,xv⟩
    · exact ⟨_,mb,fun _ => rfl,fun _ m h => (fork_root_out sc nd fd br m h).elim⟩
    refine ⟨_,part _ mv _ xv,?_,?_⟩
    · intro e
      exact (fork_root_out sc nd fd br mv ((show x=s from e) ▸ xv)).elim
    intro w mw xw
    obtain ⟨_,nx⟩ := branch_node br mv xv
    have e := fork_separate sc ((fd _).mp mv).1 ((fd _).mp mw).1 nx
      ((br _ mv).2.2 _ xv).1 ((br _ mw).2.2 _ xw).1
    subst w
    rfl)
  refine ⟨f,mf,(ev _ ((fu _).mpr (.inl rfl))).1 rfl,?_⟩
  intro v mv
  have rd := fork_membership sc nd fd br fu mv
  exact ⟨rd,fun x mx => ((ev _ ((rd _).mp mx).1).2 v mv mx).symm⟩

end
end IU11121.Spectra.FreshRows
