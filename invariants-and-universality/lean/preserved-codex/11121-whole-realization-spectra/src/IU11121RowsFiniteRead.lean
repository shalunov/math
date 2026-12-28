import IU11121RowsFusionLimit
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

theorem refine_under_slice (tree : InternalTree.Tree V.toSets κ Φ N w X v)
    (sl : RootSlice V T p v X w) (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (new : InternalTree.Tree V.toSets κ Φ N q U s) (ref : InternalTree.Refines V.toSets q p)
    (vs : V.sub v s) : InternalTree.Refines V.toSets q w := by
  obtain ⟨_,mw⟩ := tree.1
  obtain ⟨_,mq⟩ := new.1
  rintro x ⟨z,xz⟩
  have mx := (pair_domain mq xz).1
  have xx := (sl.1 _).mpr ⟨refined_domain tr new ref _ mx,
    join_sub (V:=V) vs (new.2.2 _ mx).1⟩
  refine ⟨⟨_,(mw.2 _ xx).2⟩,?_⟩
  intro k n g P c
  obtain ⟨m,h,Q,d,le⟩ := (ref x ⟨_,xz⟩).2 _ _ _ _ c
  exact ⟨m,h,Q,(slice_cell sl xx).mpr d,le⟩

def FiniteRead (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N q U D : V.obj) :=
  ∃ l B, V.mem l V.omega ∧ V.sub B D ∧ FiniteSet V B ∧
    ∀ x k, V.mem x U → Node V.toSets κ N x k → V.sub l k →
      ∃ w, V.mem w B ∧ InternalTree.Condition V.toSets κ Φ N w ∧
        ∀ p T r, InternalTree.Tree V.toSets κ Φ N p T r → InternalTree.Refines V.toSets p q →
          V.sub x r → InternalTree.Refines V.toSets p w

theorem finite_read {D₀ : V.obj} (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (df : DecidingFront V κ Φ N P D₀ a b L m p T l) (ml : V.mem l V.omega)
    (new : InternalTree.Tree V.toSets κ Φ N q U s) (ref : InternalTree.Refines V.toSets q p) :
    FiniteRead V κ Φ N q U D₀ := by
  obtain ⟨A,h,fr,all⟩ := cut_decisions std sc tree df ml
  obtain ⟨R,rr⟩ := V.relate A D₀ (push T (push p (push Φ (V.env N))))
    (fun z => ∃ w S, RootSlice V (z 2) (z 3) (z 0) S w ∧
      InternalTree.Tree V.toSets κ (z 4) (z 5) w S (z 0) ∧
      InternalTree.Refines V.toSets w (z 1) ∧ InternalTree.Condition V.toSets κ (z 4) (z 5) (z 1))
    (by
      apply D.some
      apply D.some
      apply D.both
      · unfold RootSlice
        solveTree11121 std
      repeat' first | apply codeTree std | apply codeCondition std | apply codeRefines std | apply D.both)
  obtain ⟨f,mf,pick⟩ := select rr (by
    intro v mv
    obtain ⟨w,S,sl,X,u,_,mu,cu,_,wu,_,tw,_⟩ := all _ mv
    obtain rfl := (slice_identity std sc tree (fr.2.1 _ mv) sl tw).1
    exact ⟨u,mu,w,_,sl,tw,wu,cu⟩)
  obtain ⟨B,bb⟩ := V.cut D₀ (push f (V.env A))
    (fun z => ∃ v, V.mem v (z 2) ∧ V.atPair (z 1) v (z 0)) (by sets16410)
  have fb : FiniteSet V B := by
    apply finite_of_bound _ (front_finite sc fr)
    apply image_small mf (V.refl_bound _)
    intro y my
    obtain ⟨v,mv,h⟩ := ((bb _).mp my).2
    exact ⟨v,mv,map_at mf h⟩
  refine ⟨h,B,fr.1,fun _ m => ((bb _).mp m).1,fb,?_⟩
  intro x k mx nx hk
  obtain ⟨v,mv,vx⟩ := fr.2.2.1 _ _ (refined_domain tree new ref _ mx) nx hk
  obtain ⟨w,S,sl,tr,wu,cu⟩ := pick v mv
  refine ⟨V.app f v,(bb _).mpr ⟨(mf.2 _ mv).1,v,mv,(mf.2 _ mv).2⟩,cu,?_⟩
  intro u Y y ty uq xy
  exact InternalTree.trans _ (refine_under_slice tr sl tree ty
    (InternalTree.trans _ uq ref) (join_sub (V:=V) vx xy)) wu

end
end IU11121.Spectra.FreshRows
