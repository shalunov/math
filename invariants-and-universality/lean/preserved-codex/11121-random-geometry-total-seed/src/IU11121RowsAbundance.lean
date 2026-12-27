import IU11121RowsBlocks
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


variable {a₁ i₁ b₁ μ₁ p₁ d₁ ρ₁ X₁ Y₁ U₁ S₁ T₁ F₁ α₁ : W.obj}

theorem many_hits {t : W.obj} (R : RandomOver V W k)
    (cw : V.InfiniteCard w) (nw : V.Next w k) (sl : V.sub l k) (sm : V.AtMost l V.omega)
    (hit : ∀ J, Block V k l J → ∃ m, V.mem m J ∧ W.mem (R.old m) t) :
    W.AtMost (R.old k) t := by
  obtain ⟨B,inj,rows⟩ := fresh_blocks cw nw sl sm
  obtain ⟨T,hT⟩ := W.relate (R.old k) t (push (R.old B) (W.env (R.old k)))
    (fun z => W.atPair (z 2) (z 0) (z 1) ∧ W.mem (z 1) (z 3)) (by sets16410)
  apply disjoint_codes hT
  · intro i mi
    obtain ⟨j,mj,rfl⟩ := (R.membership _ _).mp mi
    obtain ⟨J,block,read⟩ := rows _ mj
    obtain ⟨m,mm,meet⟩ := hit _ block
    exact ⟨_,meet,(lift_edge R _ _ _).mpr (read _ mm),(lift_mem R _ _).mpr (block.2.1 _ mm)⟩
  intro x y z mx my _ a b
  obtain ⟨i,mi,rfl⟩ := (R.membership _ _).mp mx
  obtain ⟨j,mj,rfl⟩ := (R.membership _ _).mp my
  obtain ⟨v,_,rfl⟩ := (R.membership _ _).mp a.2
  exact congrArg R.old (inj _ _ _ ((lift_edge R _ _ _).mp a.1) ((lift_edge R _ _ _).mp b.1))

def LargeDomain (W : ZFCModel.{0}) (w i μ a : W.obj) :=
  ∀ h, W.AtMost h w → ∃ x, W.mem x i ∧ ¬ W.mem x h ∧ ¬ NullSection W i μ a x

theorem ample_sections {w' : W.obj} (cw : V.InfiniteCard w) (nw : V.Next w k)
    (nw' : W.Next w' (R.old k))
    (pair : RichPair R i₁ b₁ μ₁ p₁ d₁ ρ₁ X₁ Y₁) (ma : W.mem a₁ d₁)
    (domain : LargeDomain W w' i₁ μ₁ a₁) :
    Ample W w' (R.old k) i₁ Y₁ a₁ := by
  intro h sh
  obtain ⟨x,mx,no,pos⟩ := domain _ sh
  obtain ⟨l,sl,sm,_,hit⟩ := (pair.2.2.2.2 _ ma).2 x mx
  obtain ⟨_,_,gr⟩ := pair.2.2.1
  refine ⟨x,mx,no,?_⟩
  intro t st
  by_contra bad
  apply smaller nw'.1 nw'.2.1
  refine ZFCModel.trans (many_hits R cw nw sl sm ?_) st
  intro J block
  obtain ⟨m,mm,meet⟩ := hit pos J block
  have mk := (lift_mem R _ _).mpr (block.2.1 _ mm)
  exact ⟨m,mm,Classical.byContradiction (fun no =>
    bad ⟨_,_,mk,no,(gr.2.2.1.2 _ mk).2,meet⟩)⟩

end
end IU11121.Spectra.FreshRows
