import IU11121RowsMassCutoff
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

theorem block_strict {a b i j d : Iℕ V} (ia : i < a) (jd : j < d) (b0 : 0 ≤ b) :
    i*d+j < a*d+b := by
  calc
    _ < i*d+d := add_lt_add_right jd _
    _ = (i+1)*d := by ring
    _ ≤ a*d := mul_le_mul_of_nonneg_right (step_le.mpr ia) (ProductSpace.N.nonneg _)
    _ ≤ _ := le_add_of_nonneg_right b0

theorem block_inj {i j i' j' d : Iℕ V} (jd : j < d) (jd' : j' < d)
    (eq : i*d+j = i'*d+j') : i = i' ∧ j = j' := by
  rcases lt_trichotomy i i' with h|rfl|h
  · exact ((block_strict h jd (ProductSpace.N.nonneg j')).ne eq).elim
  · exact ⟨rfl,add_left_cancel eq⟩
  exact ((block_strict h jd' (ProductSpace.N.nonneg j)).ne eq.symm).elim

theorem scale_children {d : Iℕ V}
    (mf : V.Map f T V.omega) (cf : ChildTickets V κ N T f s k g X)
    (cu : ChildTickets V κ N T u s k g Y)
    (ev : ∀ v, Child V.toSets κ N T s k v →
      V.app u v = (number V (V.app f v) * d).val)
    (pr : V.Product X d.val A) : V.AtMost A Y := by
  obtain ⟨r,rr⟩ := V.relate A Y (push d.val (V.env V.omega))
    (fun z => ∃ a v i j x y, z 0 = V.ordered a j ∧ a = V.ordered v i ∧ z 1 = V.ordered v y ∧
      V.mem i (z 3) ∧ V.mem j (z 2) ∧ NatMul V.toSets i (z 2) x ∧ NatAdd V.toSets x j y)
    (by repeat' first | apply codeNatAdd | apply codeNatMul | apply D.orderedEq | apply D.atom | apply D.both | apply D.some)
  apply disjoint_codes rr
  · intro z mz
    obtain ⟨a,j,ma,mj,rfl⟩ := (pr _).mp mz
    obtain ⟨v,i,ch,gv,mi,rfl⟩ := (cf _).mp ma
    have mo := V.omega_ord.1 _ (mf.2 _ ch.1).1 _ mi
    let l : Iℕ V := ⟨i,mo⟩
    let t : Iℕ V := ⟨j,V.omega_ord.1 _ d.num _ mj⟩
    have ti : t < d := ProductSpace.N.lt.mpr mj
    have ni : l < number V (V.app f v) := by
      rw [ProductSpace.N.lt,num_recover (mf.2 _ ch.1).1]
      exact mi
    have lt : V.mem (l*d+t).val (V.app u v) := by
      rw [ev _ ch]
      apply ProductSpace.N.lt.mp
      simpa only [add_zero] using block_strict ni ti (ProductSpace.N.nonneg 0)
    exact ⟨_,(cu _).mpr ⟨v,_,ch,gv,lt,rfl⟩,_,v,i,j,_,_,rfl,rfl,rfl,mo,mj,
      (mul_iff (A:=l) (B:=d)).mpr rfl,(add_iff (A:=l*d) (B:=t)).mpr rfl⟩
  rintro z w b _ _ _ ⟨a,v,i,j,x,y,ez,ea,eb,mi,mj,mx,ay⟩
    ⟨a',v',i',j',x',y',ew,ea',eb',mi',mj',mx',ay'⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) ((show b = V.ordered v y from eb).symm.trans eb')
  let l : Iℕ V := ⟨i,mi⟩
  let t : Iℕ V := ⟨j,V.omega_ord.1 _ d.num _ mj⟩
  let l' : Iℕ V := ⟨i',mi'⟩
  let t' : Iℕ V := ⟨j',V.omega_ord.1 _ d.num _ mj'⟩
  have ax := (mul_iff (A:=l) (B:=d)).mp mx
  have ax' := (mul_iff (A:=l') (B:=d)).mp mx'
  subst x x'
  have eq : l*d+t = l'*d+t' := ProductSpace.N.ext
    (((add_iff (A:=l*d) (B:=t)).mp ay).symm.trans ((add_iff (A:=l'*d) (B:=t')).mp ay'))
  obtain ⟨p,q⟩ := block_inj (ProductSpace.N.lt.mpr mj) (ProductSpace.N.lt.mpr mj') eq
  have ip : i = i' := congrArg Subtype.val p
  have jq : j = j' := congrArg Subtype.val q
  change z = V.ordered a j at ez
  change w = V.ordered a' j' at ew
  rw [ez,ew,ea,ea',ip,jq]

end
end IU11121.Spectra.FreshRows
