import IU11121RowsTerminalShares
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

def Feasible (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p T B R l m f d t k : V.obj) :=
  ∃ a b e, BudgetNumbers V d t k a b e ∧ LevelBudget V κ Φ N p T B R l m f a b e k

theorem dFeasible (std : StandardApp V) (κ : Measured.Kind)
    (Φ N p T B R l m f d t k : Nat) :
    V.D (fun z => Feasible V κ (z Φ) (z N) (z p) (z T) (z B) (z R) (z l) (z m)
      (z f) (z d) (z t) (z k)) := by
  unfold Feasible
  repeat' first | apply dBudgetNumbers | apply dLevelBudget std | apply D.some | apply D.both

theorem feasible_last (sc : Scale V.toSets Φ N) (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (tr : Truncation V κ N p T f t l) (d : Iℕ V) (B R m : V.obj)
    (ml : V.mem l V.omega) :
    Feasible V κ Φ N p T B R l m f d.val t l := by
  let b := number V t * (d+1)
  refine ⟨d.val,b.val,V.empty,?_,?_⟩
  · nth_rw 1 [← num_recover tr.2.1]
    apply (numbers_iff (k:=⟨l,ml⟩) (e:=0)).mpr
    exact ⟨times_pos (trunc_pos tr) (next_pos d),by unfold b;ring,
      by rw [mul_zero];exact ProductSpace.N.nonneg _⟩
  intro s ms nd
  have h := terminal_avoid sc tree tr ms nd d B R m
  rw [num_recover (tr.1.2 _ ms).1] at h
  exact ⟨_,_,_,(tr.1.2 _ ms).2,h⟩

theorem feasible_prev (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {d k t m : Iℕ V}
    (norm : MinNorm V p T (m+1).val) (opt : RootOptions V κ Φ N p B R m.val d.val)
    (tr : Truncation V κ N p T f t.val l) (below : V.mem k.val l)
    (ih : Feasible V κ Φ N p T B R l m.val f d.val t.val (k+1).val) :
    Feasible V κ Φ N p T B R l m.val f d.val t.val k.val := by
  obtain ⟨a,b,e,nums,lvl⟩ := ih
  let x : Iℕ V := ⟨a,nums.1⟩
  let y : Iℕ V := ⟨b,nums.2.1⟩
  let z : Iℕ V := ⟨e,nums.2.2.1⟩
  obtain ⟨bp,eq,small⟩ := (numbers_iff (a:=x) (b:=y) (e:=z) (k:=k+1) (t:=t) (d:=d)).mp nums
  obtain ⟨u,v,mu,mv,bu,bv,ev⟩ := level_weights std (a:=x) (b:=y) (e:=z) tr.1 lvl
  obtain ⟨F,sp⟩ := V.map_space (arity V.toSets κ N k.val) V.two
  let c := number V F
  let a' := maskFactor k * (c*x)
  let b' := maskFactor k * (c*y)
  let e' := nextError k c y z
  have fp := space_pos (finite_num V (arity_number sc κ k.num)) sp
  have eq' : a'*t*(d+1) = d*b' := by
    calc
      _ = maskFactor k * (c*(x*t*(d+1))) := by unfold a';ring
      _ = _ := by rw [eq];unfold b';ring
  refine ⟨a'.val,b'.val,e'.val,(numbers_iff (a:=a') (b:=b') (e:=e')).mpr
    ⟨times_pos (exp_pos (two_positive V) _) (times_pos fp bp),eq',next_error_small k c y z small⟩,?_⟩
  intro s ms nd
  have ws := (tr.1.2 _ ms).2
  rw [← num_recover (tr.1.2 _ ms).1] at ws
  by_cases hit : V.mem s B
  · have wt := trunc_bound tr ms
    rw [number_val] at wt
    exact ⟨_,_,_,ws,terminal_hit (e:=e') opt hit eq' wt l⟩
  obtain ⟨_,_,j,n,g,P,cell,nj,cr,pos⟩ := tree.2.2 _ ms
  have jk := node_level nj nd
  subst j
  let w : Iℕ V := ⟨n,cr.1⟩
  have le : m+1 ≤ w := norm s _ _ _ _ ms cell
  obtain ⟨h,he⟩ := internal_gap le
  let i := m+h
  have ne : n = (i+1).val := congrArg Subtype.val
    (show w = i+1 by rw [he];unfold i;ring)
  rw [ne] at cell cr
  have lo : V.sub m.val i.val :=
    ProductSpace.N.sub.mp (le_add_of_nonneg_right (a:=m) (ProductSpace.N.nonneg h))
  have step (w) (ch : Child V.toSets κ N T s k.val w) :=
    ev w ch.1 (by rw [next_val]; exact ch.2.1)
  obtain ⟨Y,Z,wy,wz,c₀,c₁,lc,lu,cc,cu,hi⟩ := branch_credit std sc nd cr pos ms
    (tr.2.2.2.2 _ _ _ _ _ ms cell below) tr.1 mu mv tr.2.2.2.1 bu bv sp bp
    (a:=x) (δ:=z) (fun _ ch => (step _ ch).2.2)
  exact ⟨_,_,_,ws,(shares_iff (x:=c₀) (y:=c₁) (a:=a') (b:=b') (e:=e')).mpr ⟨cc,cu,
    realize_credit std sc tree ms cell lo below hit sp mu bu wy lc bp cc (fun _ ch => (step _ ch).1),
    realize_credit std sc tree ms cell lo below hit sp mv bv wz lu bp cu (fun _ ch => (step _ ch).2.1),hi⟩⟩

end
end IU11121.Spectra.FreshRows
