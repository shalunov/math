import IU4102HighLift
import IU4102OpenPair
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N X p u v f l V₀ A B D T : V}

/-- The first stream names the prefix. The second passes through f
before the physical chart supplies all rows from l onwards. -/
def HybridRead (w a X p u v f l V₀ W₀ : V) : Prop :=
  graph W₀ (RealStream w) (el X) ∧
  ∀ q s r x A M Z, val u q s → val v q r → val f r x → val V₀ s A → val p x M →
    (val W₀ q Z ↔ Z ∈ X ∧ RawBelow A Z l ∧ RawAfter a M Z l)

theorem PhysicalChart.hybridUnique (H : ZF V) (chart : PhysicalChart w a I z o N X p)
    (ax : A ∈ X) (bx : B ∈ X) (low : RawBelow D A l) (low' : RawBelow D B l)
    (post : RawAfter a T A l) (post' : RawAfter a T B l) : A = B := by
  have ga := ((chart.space A).mp ax).family
  have gb := ((chart.space B).mp bx).family
  apply graphValUnique H ga gb
  intro i h
  by_cases il : i ∈ l
  · exact (low i il h).symm.trans (low' i il h)
  by_cases ia : i ∈ a
  · exact (post i ia il h).symm.trans (post' i ia il h)
  exact iff_of_false (fun ih => ia (typed ga ih).1) (fun ih => ia (typed gb ih).1)

theorem hybridRead (H : ZF V) (ha : ord a) (chart : PhysicalChart w a I z o N X p)
    (prod : StreamProduct w u v) (gf : graph f (RealStream w) (RealStream w))
    (la : le l a) (gg : graph V₀ (RealStream w) (el X)) :
    ∃ W₀, HybridRead w a X p u v f l V₀ W₀ := by
  obtain ⟨b,gb,eb⟩ := chain H prod.fst gg
  obtain ⟨h,gh,eh⟩ := chain H prod.snd gf
  obtain ⟨c,gc,ec⟩ := chain H gh chart.fn
  let read := fun q Z => ∃ A M, val b q A ∧ val c q M ∧ Z ∈ X ∧ RawBelow A Z l ∧ RawAfter a M Z l
  have atPair {q A M : V} (qa : val b q A) (qm : val c q M) (Z : V) :
      read q Z ↔ Z ∈ X ∧ RawBelow A Z l ∧ RawAfter a M Z l := by
    refine ⟨?_,fun ok => ⟨A,M,qa,qm,ok⟩⟩
    rintro ⟨A',M',qa',qm',ok⟩
    exact (unique gb qa' qa) ▸ (unique gc qm' qm) ▸ ok
  obtain ⟨W₀,gw,ew⟩ := codedGraph (A := RealStream w) (T := el X) H (graphSpace H w w) read
    (ex (ex (both (valF 4 3 1) (both (valF 5 3 0) (both (.mem 2 6) (both (rawBelowF 1 2 7)
      (.all (.imp (.mem 0 9) (.imp (.imp (.mem 0 8) .bot)
        (.all (iffF (valF 2 1 0) (valF 4 1 0))))))))))))
    (push b (push c (push X (push l fun _ => a))))
    (by intros; simp only [read,exS,andS,valS,rawBelowS,RawAfter,sat,iffS,Not,push])
    (by
      intro q gq
      obtain ⟨A,qa⟩ := total gb gq
      obtain ⟨M,qm⟩ := total gc gq
      obtain ⟨Z,zx,low,post⟩ := chart.highSplice H ha la (typed gb qa).2 (typed gc qm).2
      refine ⟨Z,zx,fun Y => (atPair qa qm Y).trans ⟨?_,?_⟩⟩
      · rintro ⟨yx,low',post'⟩
        exact chart.hybridUnique H yx zx low' low post' post
      rintro rfl
      exact ⟨zx,low,post⟩)
  refine ⟨W₀,gw,?_⟩
  intro q s r x A M Z qs qr rx sa xm
  have qa := (eb q A).mpr ⟨s,qs,sa⟩
  have qm := (ec q M).mpr ⟨x,(eh q x).mpr ⟨r,qr,rx⟩,xm⟩
  exact (ew q Z).trans ((and_iff_right (typed gb qa).1).trans (atPair qa qm Z))

#print axioms PhysicalChart.hybridUnique
#print axioms hybridRead
end IU4102.Native
