import IU11121RowsRecipes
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


def Reject (V : ZFCModel.{0}) (o v ω x l U s F L H a w : V.obj) :=
  ∃ A E u, SplitRecipe V a A E u ∧ Excludes V o v ω x l U s F L A u E H w

theorem dReject (V : ZFCModel.{0}) (o v ω x l U s F L H a w : Nat) :
    V.D (fun b => Reject V (b o) (b v) (b ω) (b x) (b l) (b U) (b s) (b F) (b L)
      (b H) (b a) (b w)) := by
  unfold Reject
  apply D.some
  apply D.some
  apply D.some
  apply D.both
  · unfold SplitRecipe
    sets16410
  exact dExcludes V (o+3) (v+3) (ω+3) (x+3) (l+3) (U+3) (s+3) (F+3) (L+3) 2 0 1 (H+3) (w+3)

theorem simultaneous_exclusions (cw : V.InfiniteCard w) (nw : V.Next w k)
    (mc : V.Map C k G) (sm : ∀ n, V.mem n k → V.AtMost (V.app C n) w)
    (ok : ∀ n, V.mem n k → ∀ a, V.mem a (V.app C n) →
      ∃ y, V.mem y k ∧ Reject V V.empty V.one V.omega x l U s F L H a y) :
    ∃ f, V.Map f k k ∧ ∀ n, V.mem n k → ∀ a, V.mem a (V.app C n) →
      ∃ y, V.mem y (V.app f n) ∧ Reject V V.empty V.one V.omega x l U s F L H a y := by
  let env := push V.empty (push V.one (push V.omega (push x (push l (push U
    (push s (push F (push L (push H (V.env C))))))))))
  obtain ⟨r,hr⟩ := V.relate k k env (fun b =>
    ∃ z, V.atPair (b 12) (b 0) z ∧ ∀ a, V.mem a z →
      ∃ y, V.mem y (b 1) ∧ Reject V (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8)
        (b 9) (b 10) (b 11) a y) (by
          apply D.some
          apply D.both (D.atPair V _ _ _)
          apply D.every
          apply D.imp (D.atom V _ _)
          apply D.some
          apply D.both (D.atom V _ _)
          exact dReject V 8 9 10 11 12 13 14 15 16 17 1 0)
  obtain ⟨f,mf,ev⟩ := select hr (by
    intro n mn
    obtain ⟨q,hq⟩ := V.relate (V.app C n) k env (fun b =>
      Reject V (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) (b 11) (b 0) (b 1))
      (dReject V 5 6 7 8 9 10 11 12 13 14 0 1)
    obtain ⟨u,mu,hu⟩ := select hq (ok _ mn)
    obtain ⟨z,mz,bd⟩ := bounded_next cw nw (sm _ mn) mu
    exact ⟨z,mz,_,(mc.2 _ mn).2,fun _ ma => ⟨_,bd _ ma,hu _ ma⟩⟩)
  refine ⟨f,mf,?_⟩
  intro n mn
  obtain ⟨z,p,e⟩ := ev _ mn
  change V.atPair C n z at p
  rw [map_at mc p]
  exact e

theorem split_old (R : RandomOver V W k) (split : SplitRecipe V a A E u) :
    SplitRecipe W (R.old a) (R.old A) (R.old E) (R.old u) := by
  obtain ⟨_,rfl,rfl⟩ := split
  exact ⟨_,lift_ordered R _ _,lift_ordered R _ _⟩

end
end IU11121.Spectra.FreshRows
