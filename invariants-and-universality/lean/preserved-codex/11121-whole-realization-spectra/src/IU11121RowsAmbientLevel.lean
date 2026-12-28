import IU11121RowsAmbientCount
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
variable {R : V.obj} {side : Bool}

theorem ambient_prev (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (norm : MinNorm V p T (1:Iℕ V).val)
    (ct : AmbientCount V κ N p T B f g l) {k : Iℕ V} (below : V.mem k.val l)
    (ih : AmbientLevel V κ Φ N p T B l f g (k+1).val) :
    AmbientLevel V κ Φ N p T B l f g k.val := by
  obtain ⟨b,e,nums,lvl⟩ := ih
  let y : Iℕ V := ⟨b,nums.2.1⟩
  let z : Iℕ V := ⟨e,nums.2.2.1⟩
  obtain ⟨bp,_,small⟩ := (numbers_iff (a:=0) (b:=y) (e:=z) (k:=k+1) (t:=0) (d:=0)).mp nums
  obtain ⟨F,sp⟩ := V.map_space (arity V.toSets κ N k.val) V.two
  let d := number V F
  let b' := maskFactor k * (d*y)
  let e' := nextError k d y z
  have fp := space_pos (finite_num V (arity_number sc κ k.num)) sp
  refine ⟨b'.val,e'.val,(numbers_iff (a:=0) (b:=b') (e:=e') (d:=0) (t:=0)).mpr
    ⟨times_pos (exp_pos (two_positive V) _) (times_pos fp bp),by ring,next_error_small k d y z small⟩,?_⟩
  intro s ms nd
  have put (u : Iℕ V) (cap : u ≤ b') (sv : Survives V κ Φ N p B l s u.val b'.val)
      (est : amountAt V f s * b' ≤ amountAt V g s * (u+e')) :
      ∃ x y v, V.atPair f s x ∧ V.atPair g s y ∧ AmbientCredit V κ Φ N p B l s x y b'.val e'.val v := by
    refine ⟨_,_,u.val,(ct.good.2 _ ms).2,(ct.all.2 _ ms).2,?_⟩
    rw [← num_recover (ct.good.2 _ ms).1,← num_recover (ct.all.2 _ ms).1]
    exact (ambient_credit_iff (x:=amountAt V f s) (y:=amountAt V g s)).mpr ⟨cap,sv,est⟩
  by_cases bad : V.mem s B
  · apply put 0 (ProductSpace.N.nonneg _) (.inl rfl)
    rw [ct.avoids _ ms bad,zero_mul]
    exact ProductSpace.N.nonneg _
  obtain ⟨_,_,j,n,d₀,D,cell,nj,cr,pos⟩ := tree.2.2 _ ms
  have jk := node_level nj nd
  subst j
  let w : Iℕ V := ⟨n,cr.1⟩
  have le : 1 ≤ w := norm s _ _ _ _ ms cell
  obtain ⟨i,he⟩ := internal_gap le
  have ne : n = (i+1).val := congrArg Subtype.val (show w = i+1 by rw [he,add_comm])
  rw [ne] at cell
  obtain ⟨A,ch,fa⟩ := child_set std sc nd pos
  obtain ⟨u,mu,bd,est⟩ := ambient_select std (Φ:=Φ) (b:=y) (e:=z) (k:=k) ct ch lvl
  obtain ⟨X,t,wx,_,total,eq,_⟩ := child_totals std sc nd cr pos ch fa mu (β:=y) bd sp
  obtain ⟨v,cap,sv,lower⟩ := checked_realization std sc tree ms cell
    (m:=V.empty) (fun _ m => (V.laws.empty_spec _ m).elim) below bad sp mu bd wx
    (mask_self sc (k:=k) cr) bp (R:=V.empty) (side:=false)
    (fun _ cv _ => (est _ ((ch _).mpr cv)).1)
  rw [eq] at lower
  obtain ⟨count,copies⟩ := ct.count _ _ _ _ _ _ _ ms cell below ch sp
  exact put v cap sv (ambient_step_bound (ambient_sum fa count total
    (child_count std sc nd cr pos ch fa sp) copies (b:=y) (e:=z)
    (fun _ m => (est _ m).2)) lower)

end
end IU11121.Spectra.FreshRows
