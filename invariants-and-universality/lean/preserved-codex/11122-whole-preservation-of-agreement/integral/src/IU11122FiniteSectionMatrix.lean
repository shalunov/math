import IU11122StripInduction

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable {δ α β : V.obj}

theorem initial_table (a : Probability V.toSets S c η) (b' : Probability V.toSets Y δ ν) :
    ∃ e, FeeTable V c δ e ∧ InitialFee V c δ η ν e := by
  obtain ⟨A,pr⟩ := V.cartesian c δ
  obtain ⟨B,cut⟩ := all_cuts V
  obtain ⟨_,ma⟩ := a.2.1
  obtain ⟨_,mb⟩ := b'.2.1
  obtain ⟨r,rel⟩ := V.relate A B (push η (V.env ν))
    (fun z => ∃ u v i j, z 0 = V.ordered u v ∧ V.atPair (z 2) u i ∧
      V.atPair (z 3) v j ∧ RectProduct V i j (z 1)) (by
        repeat' first | apply dRectProduct | apply D.orderedEq | apply D.some | apply D.both | apply D.atPair)
  change V.Rel A B r (fun t z => ∃ u v i j, t=V.ordered u v ∧ V.atPair η u i ∧
    V.atPair ν v j ∧ RectProduct V i j z) at rel
  obtain ⟨e,me,sel⟩ := select rel (by
    intro t mt
    obtain ⟨u,v,mu,mv,rfl⟩ := (pr _).mp mt
    obtain ⟨w,prod⟩ := rect_set (V.app η u) (V.app ν v)
    exact ⟨_,(cut _).mpr (rect_cut (a.2.2.1 _ mu) (b'.2.2.1 _ mv) prod),u,v,_,_,rfl,
      (ma.2 _ mu).2,(mb.2 _ mv).2,prod⟩)
  refine ⟨e,⟨A,B,pr,cut,me⟩,?_⟩
  intro u v mu mv
  obtain ⟨u',v',_,_,eq,ea,eb,prod⟩ := sel _ ((pr _).mpr ⟨_,_,mu,mv,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  rw [map_at ma ea,map_at mb eb]
  exact prod

def MatrixPair (V : ZFCModel.{0}) (c δ η ν α β n e g : V.obj) :=
  FeeTable V c δ e ∧ FeeTable V δ c g ∧ InverseTable V c δ e g ∧
  FeeLinear V c δ e ∧ FeeLinear V δ c g ∧ StripLaw V c δ η ν α β n e ∧ StripLaw V δ c ν η β α n g

theorem dMatrixPair (V : ZFCModel.{0}) (c δ η ν α β n e g : Nat) :
    V.D (fun s => MatrixPair V (s c) (s δ) (s η) (s ν) (s α) (s β) (s n) (s e) (s g)) := by
  unfold MatrixPair
  repeat' first | apply dFeeTable | apply dInverseTable | apply dFeeLinear | apply dStripLaw | apply D.both

/-- Internal finite biadditive content of the complement of a union
of rectangles, computed on all pairs of measurable subevents. -/
theorem finite_section_matrix (a : Probability V.toSets S c η) (b' : Probability V.toSets Y δ ν)
    (ma : V.Map α V.omega c) (mb : V.Map β V.omega δ) (mn : V.mem n V.omega) :
    ∃ e g, MatrixPair V c δ η ν α β n e g := by
  have ind := V.induct (push c (push δ (push η (push ν (push α (V.env β))))))
    (fun z => ∃ e g, MatrixPair V (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 0) e g)
    (by repeat' first | apply dMatrixPair | apply D.some)
  apply ind _ _ _ mn
  · obtain ⟨e,te,init⟩ := initial_table a b'
    obtain ⟨g,tg,eg⟩ := transpose_table te
    have init' : InitialFee V δ c ν η g := by
      intro v u mv mu
      rw [eg.eq te tg mu mv]
      exact rect_flip (a.2.2.1 _ mu) (b'.2.2.1 _ mv) (init _ _ mu mv)
    obtain ⟨le,se⟩ := initial_strip (α:=α) (β:=β) a b' te init
    obtain ⟨lg,sg⟩ := initial_strip (α:=β) (β:=α) b' a tg init'
    exact ⟨e,g,te,tg,eg,le,lg,se,sg⟩
  intro i mi ih
  change ∃ e g, MatrixPair V c δ η ν α β i e g at ih
  obtain ⟨e,g,te,tg,eg,le,lg,se,sg⟩ := ih
  have mx := (ma.2 _ mi).1
  have my := (mb.2 _ mi).1
  obtain ⟨f,tf,rm⟩ := remove_table a.1 b'.1 mx my te
  obtain ⟨h,th,fh⟩ := transpose_table tf
  have tr := rm.transpose te tf le tg th lg eg fh a.1 b'.1 mx my
  exact ⟨f,h,tf,th,fh,rm.linear te tf le a.1 b'.1 mx my,tr.linear tg th lg b'.1 a.1 my mx,
    strip_step a b' ma mb mi te tf le se rm,strip_step b' a mb ma mi tg th lg sg tr⟩

end
end IU11122
