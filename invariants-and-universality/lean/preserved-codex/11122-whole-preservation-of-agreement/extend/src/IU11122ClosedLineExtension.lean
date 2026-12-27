import IU11122RightContinuity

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

theorem extend_test {P : V.obj → Prop} (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (op : OpenOnLine V S w) (dif : Diff V.toSets S w T)
    (paths : PathFamily V S T f e) (trace : FollowsPaths V S T e g)
    (conv : PreservesBetween V P)
    (test : ∀ h, LineContinuous V S h → LineOpen V S (fun z => P (V.app h z)))
    (rel : LineOpen V T (fun z => P (V.app f z))) (mt : V.mem t T) :
    LineOpen V S (fun z => P (V.app g z)) := by
  intro x mx hit
  have cx := (hs _).mp mx
  have near : LocalWindow V x (fun z => P (V.app g z)) := by
    by_cases xt : V.mem x T
    · rw [follows_on paths trace mx xt] at hit
      obtain ⟨l,r,_,win,good⟩ := rel x xt hit
      have left := from_left hs op dif paths trace conv test xt win good
      have right := from_right hs op dif paths trace conv test xt win good
      exact (both_windows cx left right).weaken (fun _ cy h => (cut_total cy cx).elim h.1 h.2)
    obtain ⟨a,b,br⟩ := make_bracket hs op dif mx mt
    have p := paths _ _ br.1 br.2.1 br.ordered
    rw [trace _ mx _ _ br] at hit
    have loc := path_local hs (test _ p.1) mx hit
    have gap := same_gap_window hs op dif mx xt
    refine (both_windows cx loc gap).weaken ?_
    rintro y cy ⟨hy,sy⟩
    rwa [trace _ ((hs _).mpr cy) _ _ (br.move sy)]
  obtain ⟨_,_,win,all⟩ := near
  exact ⟨_,_,ordered_window cx win,win,fun _ my => all _ ((hs _).mp my)⟩

/-- A continuous restriction to a nonempty relatively closed set on
the internal signed line extends to a continuous self-map. The proof
uses order-convex paths inside each gap, with constant exterior tails. -/
theorem closed_line_extension (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (op : OpenOnLine V S w) (dif : Diff V.toSets S w T)
    (cont : LineContinuousOn V S f T) (mt : V.mem t T) :
    ∃ g, LineContinuous V S g ∧ ∀ x, V.mem x T → V.app g x = V.app f x := by
  obtain ⟨e,g,paths,mg,trace⟩ := assemble_paths hs op dif cont.1 mt
  refine ⟨g,⟨mg,?_⟩,fun _ m => follows_on paths trace (cont.2.1 _ m) m⟩
  intro q sq
  obtain ⟨lo,hi⟩ := cont.2.2 q sq
  constructor
  · have cv : PreservesBetween V (fun y => V.mem q y) := by
      rintro a b y (⟨h,_⟩|⟨h,_⟩) ma mb
      · exact h _ ma
      exact h _ mb
    exact extend_test hs op dif paths trace cv (fun _ c => (c.2 q sq).1) lo mt
  have cv : PreservesBetween V (fun y => UnderCode V y q) := by
    rintro a b y (⟨_,h⟩|⟨_,h⟩) ma mb
    · exact mb.lower h
    exact ma.lower h
  exact extend_test hs op dif paths trace cv (fun _ c => (c.2 q sq).2) hi mt

end
end IU11122
