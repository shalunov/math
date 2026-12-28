import IU11121RowsLevelStep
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

theorem backward_budget (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {d k t m l : Iℕ V}
    (norm : MinNorm V p T (m+1).val) (opt : RootOptions V κ Φ N p B R m.val d.val)
    (tr : Truncation V κ N p T f t.val l.val) (below : k ≤ l) :
    Feasible V κ Φ N p T B R l.val m.val f d.val t.val k.val := by
  have ind := V.induct
    (push Φ (push N (push p (push T (push B (push R (push l.val (push m.val
      (push f (push d.val (push t.val (V.env V.omega))))))))))))
    (fun z => ∀ j, V.mem j (z 12) → NatAdd V.toSets j (z 0) (z 7) →
      Feasible V κ (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) (z 11) j)
    (by repeat' first | apply dFeasible std | apply codeNatAdd | apply D.every | apply D.imp | apply D.atom)
  obtain ⟨w,eq⟩ := internal_gap below
  refine ind ?_ ?_ _ w.num k.val k.num ((add_iff (A:=k) (B:=w)).mpr (congrArg Subtype.val eq))
  · intro j mj sum
    let a : Iℕ V := ⟨j,mj⟩
    have le := (add_iff (A:=a) (B:=0)).mp sum
    rw [add_zero] at le
    have sj : j = l.val := le.symm
    subst j
    exact feasible_last sc tree tr d B R m.val l.num
  intro i mi ih j mj sum
  let a : Iℕ V := ⟨j,mj⟩
  let b : Iℕ V := ⟨i,mi⟩
  change NatAdd V.toSets a.val (V.succ b.val) l.val at sum
  rw [← next_val,add_iff] at sum
  have eq' : l = a+1+b := by
    rw [show l = a+(b+1) from ProductSpace.N.ext sum]
    ring
  have le : a+1 ≤ l := by rw [eq'];exact le_add_of_nonneg_right (ProductSpace.N.nonneg _)
  exact feasible_prev std sc tree norm opt tr (ProductSpace.N.lt.mp (step_le.mp le))
    (ih _ (a+1).num ((add_iff (A:=a+1) (B:=b)).mpr (congrArg Subtype.val eq')))

theorem root_budget (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {d k t m l : Iℕ V} (nd : Node V.toSets κ N r k.val)
    (norm : MinNorm V p T (m+1).val) (opt : RootOptions V κ Φ N p B R m.val d.val)
    (tr : Truncation V κ N p T f t.val l.val) (below : k ≤ l) :
    ∃ a b e x y : Iℕ V, 0 < b ∧ a*t*(d+1)=d*b ∧ internalExp 2 k*e ≤ b ∧
      x ≤ b ∧ y ≤ b ∧ BranchSuccess V κ Φ N p B R l.val m.val r x.val b.val false ∧
      BranchSuccess V κ Φ N p B R l.val m.val r y.val b.val true ∧
      number V (V.app f r) * a ≤ x+y+e := by
  obtain ⟨a,b,e,nums,lvl⟩ := backward_budget std sc tree norm opt tr below
  let A : Iℕ V := ⟨a,nums.1⟩
  let B' : Iℕ V := ⟨b,nums.2.1⟩
  let E : Iℕ V := ⟨e,nums.2.2.1⟩
  obtain ⟨bp,eq,small⟩ := (numbers_iff (a:=A) (b:=B') (e:=E) (k:=k) (t:=t) (d:=d)).mp nums
  obtain ⟨w,x,y,pw,h⟩ := lvl _ tree.2.1 nd
  rw [← map_at tr.1 pw,← num_recover (tr.1.2 _ tree.2.1).1] at h
  exact ⟨A,B',E,⟨x,h.1⟩,⟨y,h.2.1⟩,bp,eq,small,(shares_iff (a:=A) (b:=B') (e:=E)
    (w:=number V (V.app f r)) (x:=⟨x,h.1⟩) (y:=⟨y,h.2.1⟩)).mp h⟩

end
end IU11121.Spectra.FreshRows
