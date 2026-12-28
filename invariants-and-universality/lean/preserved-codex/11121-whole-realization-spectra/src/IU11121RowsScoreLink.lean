import IU11121RowsLargestScore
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

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

def LocalLink (V : ZFCModel.{0}) (T v B C : V.obj) :=
  ∀ x, V.mem x T → V.sub v x → V.mem x B → V.mem x C

theorem survival_link (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (link : LocalLink V T v B C) (h : Survives V κ Φ N p C l v a b) :
    Survives V κ Φ N p B l v a b := by
  rcases h with hz|⟨q,U,⟨tr,ref,pr⟩,ms⟩
  · exact .inl hz
  simp only [Bool.false_eq_true,ite_false] at pr
  refine .inr ⟨q,U,⟨tr,ref,?_⟩,ms⟩
  simp only [Bool.false_eq_true,ite_false]
  exact ⟨pr.1,fun x i mx nx il mb => pr.2 _ _ mx nx il
    (link _ (refined_domain tree tr ref _ mx) (tr.2.2 _ mx).1 mb)⟩

def GreatestRow (V : ZFCModel.{0}) (κ : Measured.Kind)
    (Φ N p B l s J h : V.obj) (b : Iℕ V) :=
  ScoreRow V κ Φ N p B l s J b.val h ∧
    ∀ j, V.mem j J → ∀ c : Iℕ V, c ≤ b →
      Survives V κ Φ N p (V.app B j) l s c.val b.val → c ≤ amountAt V h j

theorem column_bound (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (ch : ChildrenAt V κ N T s k A)
    (rows : ∀ v, V.mem v A → ScoreRow V κ Φ N p C l v J β.val (V.app H v))
    (ev : ∀ v, V.mem v A → V.app f v = V.app (V.app H v) j)
    (mj : V.mem j J) (cv : Child V.toSets κ N T s k v)
    (link : LocalLink V T v B (V.app C j)) :
    BranchSuccess V κ Φ N p B V.empty l V.empty v (V.app f v) β.val false := by
  have m := (ch _).mpr cv
  rw [ev _ m]
  exact survival_link tree link ((rows _ m).2 _ mj).2

theorem score_plain (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {k n : Iℕ V} (ms : V.mem s T) (cp : InternalTree.Cell V.toSets p s k.val (n+1).val g P)
    (below : V.mem k.val l) (sp : Space V (arity V.toSets κ N k.val) F)
    (ch : ChildrenAt V κ N T s k.val A)
    (rows : ∀ v, V.mem v A → ScoreRow V κ Φ N p C l v J β.val (V.app H v))
    (top : GreatestRow V κ Φ N p B l s J h (maskFactor k * (number V F * β)))
    (bp : 0 < β) (mj : V.mem j J) (col : MatrixColumn V κ N T A s k.val g H j β.val α)
    (fresh : ¬ V.mem s (V.app B j))
    (link : ∀ v, Child V.toSets κ N T s k.val v → LocalLink V T v (V.app B j) (V.app C j)) :
    maskFactor k * (α * internalExp 2 (number V g)) ≤
      amountAt V h j + 2*(number V F * β) := by
  obtain ⟨f,X,mf,bd,ev,wx,eq⟩ := col
  have cr := (cell_data tree ms cp).2.1
  obtain ⟨c,cap,sv,le⟩ := checked_realization std sc tree ms cp
    (m:=V.empty) (fun _ m => (V.laws.empty_spec _ m).elim) below fresh sp mf bd wx
    (mask_self sc (k:=k) cr) bp (R:=V.empty) (side:=false)
    (fun _ cv _ => column_bound tree ch rows ev mj cv (link _ cv))
  rw [eq] at le
  exact le.trans (add_le_add_left (top.2 _ mj c cap sv) _)

end
end IU11121.Spectra.FreshRows
