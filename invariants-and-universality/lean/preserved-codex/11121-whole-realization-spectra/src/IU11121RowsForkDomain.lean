import IU11121RowsBranchCredit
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

def ForkDomain (V : ZFCModel.{0}) (κ : Measured.Kind) (N T s k Q A : V.obj) :=
  ∀ v, V.mem v A ↔ Child V.toSets κ N T s k v ∧ V.mem (V.app v k) Q

theorem fork_domain (std : StandardApp V) (sc : Scale V.toSets Φ N) (T Q s : V.obj)
    (κ : Measured.Kind) (mk : V.mem k V.omega) :
    ∃ A, ForkDomain V κ N T s k Q A ∧ FiniteSet V A := by
  obtain ⟨A,rd⟩ := V.cut T (push N (push T (push s (push k (V.env Q)))))
    (fun z => Child V.toSets κ (z 1) (z 2) (z 3) (z 4) (z 0) ∧ V.mem (V.app (z 0) (z 4)) (z 5))
    (by solveTree11121 std)
  have fd : ForkDomain V κ N T s k Q A := fun _ =>
    (rd _).trans ⟨fun l => l.2,fun l => ⟨l.1.1,l⟩⟩
  obtain ⟨H,fh,all⟩ := node_height_bound sc (upto V (V.succ k))
  exact ⟨A,fd,fin_sub fh fun _ l => all _ _ _ ((fd _).mp l).1.2.1
    (upto_mem (V.laws.infinity.1.2 _ mk))⟩

theorem node_compare (sc : Scale V.toSets Φ N)
    (nu : Node V.toSets κ N u i) (nv : Node V.toSets κ N v j)
    (nx : Node V.toSets κ N x k) (ux : V.sub u x) (vx : V.sub v x) (ij : V.sub i j) :
    V.sub u v := by
  have mu := node_map sc nu
  have mv := node_map sc nv
  have mx := node_map sc nx
  intro z mz
  obtain ⟨t,mt,rfl⟩ := mu.1 _ mz
  have e := (map_at mx (ux _ (mu.2 _ mt).2)).symm.trans (map_at mx (vx _ (mv.2 _ (ij _ mt)).2))
  exact e.symm ▸ (mv.2 _ (ij _ mt)).2

theorem fork_separate (sc : Scale V.toSets Φ N)
    (cu : Child V.toSets κ N T s k u) (cv : Child V.toSets κ N T s k v)
    (nx : Node V.toSets κ N x i) (ux : V.sub u x) (vx : V.sub v x) : u = v :=
  V.laws.ext _ _ (fun _ => ⟨node_compare sc cu.2.1 cv.2.1 nx ux vx (fun _ m => m) _,
    node_compare sc cv.2.1 cu.2.1 nx vx ux (fun _ m => m) _⟩)

theorem child_strict (sc : Scale V.toSets Φ N) (nd : Node V.toSets κ N s k)
    (cv : Child V.toSets κ N T s k v) : ¬ V.sub v s := by
  intro vs
  have mk := (V.mem_succ k k).mpr (.inr rfl)
  have bad := (pair_domain (node_map sc nd) (vs _ ((node_map sc cv.2.1).2 _ mk).2)).1
  exact (lt_irrefl (number V k)) (ProductSpace.N.lt.mpr (by rw [num_recover nd.1];exact bad))

theorem fork_segment (sc : Scale V.toSets Φ N) (nd : Node V.toSets κ N s k)
    (cv : Child V.toSets κ N T s k v) (nx : Node V.toSets κ N x j)
    (nu : Node V.toSets κ N u i) (su : V.sub s u) (ux : V.sub u x) (vx : V.sub v x) :
    u = s ∨ V.sub v u := by
  let a : Iℕ V := ⟨k,nd.1⟩
  let b : Iℕ V := ⟨i,nu.1⟩
  rcases le_or_gt b a with l|l
  · have us := node_compare sc nu nd nx ux (join_sub (V:=V) su ux) (ProductSpace.N.sub.mp l)
    exact .inl (V.laws.ext _ _ fun _ => ⟨us _,su _⟩)
  have sub := ProductSpace.N.sub.mp (step_le.mpr l)
  rw [next_val] at sub
  exact .inr (node_compare sc cv.2.1 nu nx vx ux sub)

end
end IU11121.Spectra.FreshRows
