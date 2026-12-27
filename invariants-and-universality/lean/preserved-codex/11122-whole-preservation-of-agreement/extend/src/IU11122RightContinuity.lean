import IU11122LeftContinuity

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

theorem from_right {P : V.obj → Prop} (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (op : OpenOnLine V S w) (dif : Diff V.toSets S w T)
    (paths : PathFamily V S T f e) (trace : FollowsPaths V S T e g)
    (conv : PreservesBetween V P)
    (test : ∀ h, LineContinuous V S h → LineOpen V S (fun z => P (V.app h z)))
    (xt : V.mem x T) (win : OpenTest V l r x)
    (good : ∀ t, V.mem t T → OpenTest V l r t → P (V.app f t)) :
    LocalWindow V x (fun y => V.sub x y → P (V.app g y)) := by
  have st : V.sub T S := fun _ m => ((dif _).mp m).1
  have mx := st _ xt
  have cx := (hs _).mp mx
  have px := good _ xt win
  have near : LocalWindow V x (fun y => UnderCode V y r) := member_negative_side cx win.2
  by_cases acc : ∃ t, V.mem t T ∧ UnderCode V t r ∧ ¬V.sub t x
  · obtain ⟨t,mt,rt,n⟩ := acc
    have ct := (hs _).mp (st _ mt)
    obtain ⟨p,q,lt,np,mq⟩ := gap_bands ct n
    have neg : LocalWindow V x (fun y => UnderCode V y q) :=
      member_negative_side cx ⟨p,lt,np⟩
    refine neg.weaken ?_
    intro y cy qy xy
    have yt := (cut_total cy ct).resolve_right (fun h => qy.no cy (h _ mq))
    have my := (hs _).mpr cy
    obtain ⟨a,b,br⟩ := make_bracket hs op dif my xt
    have xa := (br.2.2.1 _ xt xy).1
    have bt := (br.2.2.2.1 _ mt yt).1
    exact bracket_value paths trace conv my br
      (good _ br.1 ⟨xa _ win.1,rt.lower (cut_chain br.ordered bt)⟩)
      (good _ br.2.1 ⟨br.ordered _ (xa _ win.1),rt.lower bt⟩)
  by_cases haveY : ∃ y, V.mem y S ∧ UnderCode V y r ∧ V.sub x y ∧ ¬V.sub y x
  · obtain ⟨y,my,ry,xy,ny⟩ := haveY
    obtain ⟨a,b,br⟩ := make_bracket hs op dif my xt
    have all (t) (mt : V.mem t T) (rt : UnderCode V t r) : V.sub t x :=
      Classical.byContradiction fun no => acc ⟨t,mt,rt,no⟩
    obtain ⟨xa,ay⟩ := br.2.2.1 _ xt xy
    have eq : a=x := sub_eq (V:=V) (all _ br.1 (ry.lower ay)) xa
    subst a
    have h := paths _ _ br.1 br.2.1 br.ordered
    have hit := path_local hs (test _ h.1) mx (by rw [h.2.1]; exact px)
    refine (both_windows cx near hit).weaken ?_
    rintro z cz ⟨rz,hz⟩ xz
    have mz := (hs _).mpr cz
    by_cases zx : V.sub z x
    · rw [sub_eq (V:=V) zx xz,follows_on paths trace mx xt]
      exact px
    have gap := same_gap_of_free hs st my mz (fun t mt =>
      ⟨fun yt tz => ny (cut_chain yt (all _ mt (rz.lower tz))),
        fun zt ty => zx (cut_chain zt (all _ mt (ry.lower ty)))⟩)
    rwa [trace _ mz _ _ (br.move gap)]
  refine near.weaken ?_
  intro y cy ry xy
  have yx : V.sub y x := Classical.byContradiction fun n => haveY ⟨_,(hs _).mpr cy,ry,xy,n⟩
  rw [sub_eq (V:=V) yx xy,follows_on paths trace mx xt]
  exact px

end
end IU11122
