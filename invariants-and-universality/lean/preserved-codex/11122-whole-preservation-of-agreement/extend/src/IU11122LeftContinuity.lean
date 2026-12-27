import IU11122GapContinuity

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

def PreservesBetween (V : ZFCModel.{0}) (P : V.obj → Prop) :=
  ∀ a b z, BetweenValues V a b z → P a → P b → P z

theorem bracket_value {P : V.obj → Prop}
    (paths : PathFamily V S T f e) (trace : FollowsPaths V S T e g)
    (conv : PreservesBetween V P) (my : V.mem y S) (br : Bracket V T y a b)
    (pa : P (V.app f a)) (pb : P (V.app f b)) : P (V.app g y) := by
  rw [trace _ my _ _ br]
  exact conv _ _ _ ((paths _ _ br.1 br.2.1 br.ordered).2.2.2 _ my) pa pb

theorem from_left {P : V.obj → Prop} (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (op : OpenOnLine V S w) (dif : Diff V.toSets S w T)
    (paths : PathFamily V S T f e) (trace : FollowsPaths V S T e g)
    (conv : PreservesBetween V P)
    (test : ∀ h, LineContinuous V S h → LineOpen V S (fun z => P (V.app h z)))
    (xt : V.mem x T) (win : OpenTest V l r x)
    (good : ∀ t, V.mem t T → OpenTest V l r t → P (V.app f t)) :
    LocalWindow V x (fun y => V.sub y x → P (V.app g y)) := by
  have st : V.sub T S := fun _ m => ((dif _).mp m).1
  have mx := st _ xt
  have cx := (hs _).mp mx
  have px := good _ xt win
  have near : LocalWindow V x (fun y => V.mem l y) := member_positive_side cx win.1
  by_cases acc : ∃ t, V.mem t T ∧ V.mem l t ∧ ¬V.sub x t
  · obtain ⟨t,mt,lt,n⟩ := acc
    obtain ⟨p,mp,np⟩ := cut_gap n
    have pos : LocalWindow V x (fun y => V.mem p y) := member_positive_side cx mp
    refine pos.weaken ?_
    intro y cy py yx
    have ty := (cut_total ((hs _).mp (st _ mt)) cy).resolve_right (fun h => np (h _ py))
    have my := (hs _).mpr cy
    obtain ⟨a,b,br⟩ := make_bracket hs op dif my xt
    have ta := (br.2.2.1 _ mt ty).1
    have bx := (br.2.2.2.1 _ xt yx).1
    exact bracket_value paths trace conv my br
      (good _ br.1 ⟨ta _ lt,UnderCode.lower win.2 (cut_chain br.ordered bx)⟩)
      (good _ br.2.1 ⟨br.ordered _ (ta _ lt),UnderCode.lower win.2 bx⟩)
  by_cases haveY : ∃ y, V.mem y S ∧ V.mem l y ∧ V.sub y x ∧ ¬V.sub x y
  · obtain ⟨y,my,ly,yx,ny⟩ := haveY
    obtain ⟨a,b,br⟩ := make_bracket hs op dif my xt
    have all (t) (mt : V.mem t T) (lt : V.mem l t) : V.sub x t :=
      Classical.byContradiction fun no => acc ⟨t,mt,lt,no⟩
    obtain ⟨bx,yb⟩ := br.2.2.2.1 _ xt yx
    have eq : b=x := sub_eq (V:=V) bx (all _ br.2.1 (yb _ ly))
    subst b
    have h := paths _ _ br.1 br.2.1 br.ordered
    have hit := path_local hs (test _ h.1) mx (by rw [h.2.2.1]; exact px)
    refine (both_windows cx near hit).weaken ?_
    rintro z cz ⟨lz,hz⟩ zx
    have mz := (hs _).mpr cz
    by_cases xz : V.sub x z
    · rw [sub_eq (V:=V) zx xz,follows_on paths trace mx xt]
      exact px
    have gap := same_gap_of_free hs st my mz (fun t mt =>
      ⟨fun yt tz => xz (cut_chain (all _ mt (yt _ ly)) tz),
        fun zt ty => ny (cut_chain (all _ mt (zt _ lz)) ty)⟩)
    rwa [trace _ mz _ _ (br.move gap)]
  refine near.weaken ?_
  intro y cy ly yx
  have xy : V.sub x y := Classical.byContradiction fun n => haveY ⟨_,(hs _).mpr cy,ly,yx,n⟩
  rw [sub_eq (V:=V) yx xy,follows_on paths trace mx xt]
  exact px

end
end IU11122
