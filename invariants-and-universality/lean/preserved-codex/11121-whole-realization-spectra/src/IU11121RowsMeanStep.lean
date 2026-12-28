import IU11121RowsMeanTerminal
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

theorem select_means (std : StandardApp V) {k a b e : Iℕ V}
    (mf : V.Map f T V.omega) (ch : ChildrenAt V κ N T s k.val A)
    (fj : FiniteSet V J) (lvl : LevelMean V κ Φ N p T B l J (number V J).val a.val b.val e.val f (k+1).val) :
    ∃ H Z, V.Map H A Z ∧ ∀ v, V.mem v A →
      ScoreRow V κ Φ N p (V.app B (k+1).val) l v J b.val (V.app H v) ∧
      number V J * (amountAt V f v*a) ≤ unitTotal V J (V.app H v) + number V J * e := by
  obtain ⟨Z,z⟩ := V.map_space J V.omega
  obtain ⟨R,rr⟩ := V.relate A Z
    (push Φ (push N (push p (push (V.app B (k+1).val) (push l (push J
      (push (number V J).val (push a.val (push b.val (push e.val (V.env f)))))))))))
    (fun x => ∃ w, V.atPair (x 12) (x 0) w ∧ RowEstimate V κ (x 2) (x 3) (x 4)
      (x 5) (x 6) (x 0) (x 7) (x 8) (x 9) (x 10) (x 11) w (x 1))
    (by repeat' first | apply dRowEstimate std | apply D.atPair | apply D.some | apply D.both)
  obtain ⟨H,mh,ev⟩ := select rr (by
    intro v mv
    have cv := (ch _).mp mv
    obtain ⟨h,w,_,fw,rfl,est⟩ := lvl _ cv.1 (by rw [next_val];exact cv.2.1)
    exact ⟨h,(z _).mpr est.1.1,w,fw,est⟩)
  refine ⟨H,Z,mh,?_⟩
  intro v mv
  obtain ⟨w,fw,est⟩ := ev _ mv
  have eq : V.app f v = w := map_at mf fw
  subst w
  apply (row_estimate fj (w:=amountAt V f v)).mp
  rw [amountAt,num_recover (mf.2 _ ((ch _).mp mv).1).1]
  exact est

theorem mean_prev (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {d k t : Iℕ V} (norm : MinNorm V p T (1:Iℕ V).val)
    (tr : Truncation V κ N p T f t.val l) (below : V.mem k.val l)
    (fj : FiniteSet V J)
    (links : ∀ s, V.mem s T → Node V.toSets κ N s k.val →
      StepLinks V κ N k.val T s (V.app B k.val) (V.app B (k+1).val) J)
    (ih : MeanBound V κ Φ N p T B l J (number V J).val d.val t.val f (k+1).val) :
    MeanBound V κ Φ N p T B l J (number V J).val d.val t.val f k.val := by
  obtain ⟨a,b,e,nums,lvl⟩ := ih
  let x : Iℕ V := ⟨a,nums.1⟩
  let y : Iℕ V := ⟨b,nums.2.1⟩
  let z : Iℕ V := ⟨e,nums.2.2.1⟩
  obtain ⟨bp,eq,small⟩ := (numbers_iff (a:=x) (b:=y) (e:=z) (k:=k+1) (t:=t) (d:=d)).mp nums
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
  obtain ⟨_,_,j,n,g,P,cell,nj,cr,pos⟩ := tree.2.2 _ ms
  have jk := node_level nj nd
  subst j
  let w : Iℕ V := ⟨n,cr.1⟩
  have le : 1 ≤ w := norm s _ _ _ _ ms cell
  obtain ⟨i,he⟩ := internal_gap le
  have ne : n = (i+1).val := congrArg Subtype.val (show w = i+1 by rw [he,add_comm])
  rw [ne] at cell
  obtain ⟨A,ch,fa⟩ := child_set std sc nd pos
  obtain ⟨H,Z,mh,rows⟩ := select_means std (a:=x) (b:=y) (e:=z) (k:=k) tr.1 ch fj lvl
  obtain ⟨h,score,avg⟩ := node_average std sc tree ms cell below sp ch fa tr.1 tr.2.2.2.1
    (tr.2.2.2.2 _ _ _ _ _ ms cell below) fj bp mh (fun _ m => (rows _ m).1)
    (a:=x) (e:=z) (fun _ m => (rows _ m).2) (links _ ms nd)
  refine ⟨h,_,_,(tr.1.2 _ ms).2,rfl,?_⟩
  rw [← num_recover (tr.1.2 _ ms).1]
  exact (row_estimate fj (a:=a') (b:=b') (e:=e') (w:=amountAt V f s)).mpr ⟨score,avg⟩

end
end IU11121.Spectra.FreshRows
