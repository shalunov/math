import IU11121RowsBlockSwap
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

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

def Parallel (V : ZFCModel.{0}) (f h : V.obj) :=
  ∀ i n, V.mem i V.two → V.mem n V.omega →
    V.app h (V.ordered i n) = V.ordered i (V.app f n)

theorem parallel_lens (sp : Space V J X) (sq : ProdSet V.toSets V.two V.omega J)
    (mf : V.Map f V.omega V.omega) (inj : V.InjOn f V.omega) :
    ∃ h p, Lens V J X J X h p ∧ Parallel V f h := by
  obtain ⟨r,rd⟩ := V.relate J J (V.env f)
    (fun z => ∃ i n m, z 0 = V.ordered i n ∧ V.atPair (z 2) n m ∧ z 1 = V.ordered i m)
    (by sets16410)
  obtain ⟨h,mh,ev⟩ := select rd (by
    intro z mz
    obtain ⟨i,n,mi,mn,rfl⟩ := (sq _).mp mz
    exact ⟨_,(prod_mem sq).mpr ⟨mi,(mf.2 _ mn).1⟩,i,n,_,rfl,(mf.2 _ mn).2,rfl⟩)
  have par : Parallel V f h := by
    intro i n mi mn
    obtain ⟨k,t,a,e,m,v⟩ := ev _ ((prod_mem sq).mpr ⟨mi,mn⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    exact v.trans (congrArg _ (map_at mf m).symm)
  have ih : V.InjOn h J := by
    intro x y mx my e
    obtain ⟨i,n,mi,mn,rfl⟩ := (sq _).mp mx
    obtain ⟨j,k,mj,mk,rfl⟩ := (sq _).mp my
    rw [par _ _ mi mn,par _ _ mj mk] at e
    obtain ⟨rfl,t⟩ := ordered_inj (M:=V) e
    rw [inj _ _ mn mk t]
  obtain ⟨p,ln⟩ := lens_of sp sp mh ih
  exact ⟨h,p,ln,par⟩

theorem block_bound (sq : ProdSet V.toSets V.two V.omega J)
    (fin : FiniteSubset V.toSets U J) :
    ∃ a : Iℕ V, ∀ i n, V.mem (V.ordered i n) U → V.mem n a.val := by
  obtain ⟨R,rr⟩ := V.relate U V.omega (V.env U)
    (fun z => ∃ i, z 0 = V.ordered i (z 1)) (by sets16410)
  obtain ⟨h,mh,ev⟩ := select rr (by
    intro z mz
    obtain ⟨i,j,_,mj,eq⟩ := (sq _).mp (fin.1 _ mz)
    exact ⟨j,mj,i,eq⟩)
  obtain ⟨e,bound⟩ := numeric_image_bound fin.2 mh
  refine ⟨e,?_⟩
  intro i n mn
  obtain ⟨k,eq⟩ := ev _ mn
  exact (ordered_inj (M:=V) eq).2.symm ▸ bound _ mn

theorem shift_stream (_std : StandardApp V) (a : Iℕ V) :
    ∃ g, V.Map g V.omega V.omega ∧ V.InjOn g V.omega ∧
      ∀ n : Iℕ V, V.app g n.val = (n+a).val := by
  obtain ⟨r,rd⟩ := V.relate V.omega V.omega (V.env a.val)
    (fun z => NatAdd V.toSets (z 0) (z 2) (z 1)) (by solveTree11121 _std)
  obtain ⟨g,mg,ev⟩ := select rd (by
    intro i mi
    let n : Iℕ V := ⟨i,mi⟩
    exact ⟨_,(n+a).num,(add_iff (A:=n) (B:=a)).mpr rfl⟩)
  have read (n : Iℕ V) : V.app g n.val = (n+a).val := add_iff.mp (ev _ n.num)
  refine ⟨g,mg,?_,read⟩
  intro x y mx my eq
  have e := (read ⟨x,mx⟩).symm.trans (eq.trans (read ⟨y,my⟩))
  let i : Iℕ V := ⟨x,mx⟩
  let j : Iℕ V := ⟨y,my⟩
  have h : i+a = j+a := ProductSpace.N.ext e
  have k : i = j := add_right_cancel h
  exact congrArg Subtype.val k

theorem BlockSwap.inject (bs : BlockSwap V n f) : V.InjOn f V.omega := by
  intro i j mi mj eq
  exact (bs.2.1 _ mi).symm.trans ((congrArg _ eq).trans (bs.2.1 _ mj))

end
end IU11121.Spectra.FreshRows
