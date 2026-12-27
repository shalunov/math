import IU11121ReadRestriction
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

open IU11121.Extension IU11121.Forcing

/-- Two copies of every index allow the two readings to be completed
to disjoint injections without assuming an infinite original index. -/
def Switch (V : ZFCModel.{0}) (j s h v w : V.obj) :=
  ∀ z, V.mem z j → (V.mem z s → V.app h z = V.ordered v z) ∧
    (¬ V.mem z s → V.app h z = V.ordered w z)

theorem switch_map (cart : ProdSet V.toSets V.two j i) (s : V.obj)
    (mv : V.mem v V.two) (mw : V.mem w V.two) :
    ∃ h, V.Map h j i ∧ V.InjOn h j ∧ Switch V j s h v w := by
  obtain ⟨R,hr⟩ := V.relate j i (push s (push v (V.env w)))
    (fun e => (V.mem (e 0) (e 2) → e 1 = V.ordered (e 3) (e 0)) ∧
     (¬ V.mem (e 0) (e 2) → e 1 = V.ordered (e 4) (e 0))) (by sets16410)
  obtain ⟨h,m,r⟩ := select hr (by
    intro z hz
    by_cases t : V.mem z s
    · exact ⟨_,(prod_mem cart).mpr ⟨mv,hz⟩,fun _ => rfl,fun n => (n t).elim⟩
    exact ⟨_,(prod_mem cart).mpr ⟨mw,hz⟩,fun m => (t m).elim,fun _ => rfl⟩)
  have sw : Switch V j s h v w := r
  have val (z) (hz : V.mem z j) : ∃ u, V.app h z = V.ordered u z := by
    by_cases t : V.mem z s
    · exact ⟨_,(sw z hz).1 t⟩
    exact ⟨_,(sw z hz).2 t⟩
  refine ⟨h,m,?_,sw⟩
  intro a d ha hd eq
  obtain ⟨u,hu⟩ := val _ ha
  obtain ⟨t,ht⟩ := val _ hd
  exact (ordered_inj (M := V) (hu.symm.trans (eq.trans ht))).2

theorem two_copies (cart : ProdSet V.toSets V.two j i)
    (dis : Disjoint V.toSets s t) :
    ∃ h l r, V.Map h j i ∧ V.InjOn h j ∧ V.Map l j i ∧ V.InjOn l j ∧
      V.Map r j i ∧ V.InjOn r j ∧ ApartAxes V j h l ∧
      (∀ z, V.mem z j → V.mem z s → V.app h z = V.app r z) ∧
      (∀ z, V.mem z j → V.mem z t → V.app l z = V.app r z) := by
  have z := (two_iff V.laws _).mpr (.inl rfl)
  have o := (two_iff V.laws _).mpr (.inr rfl)
  obtain ⟨h,mh,ih,sh⟩ := switch_map cart s z o
  obtain ⟨l,ml,il,sl⟩ := switch_map cart s o z
  obtain ⟨r,mr,ir,sr⟩ := switch_map cart s z z
  refine ⟨h,l,r,mh,ih,ml,il,mr,ir,?_,fun i m b =>
    ((sh _ m).1 b).trans ((sr _ m).1 b).symm,?_⟩
  · intro a b ma mb eq
    have ha := sh _ ma
    have hb := sl _ mb
    have diff := one_ne V.laws
    by_cases sa : V.mem a s <;> by_cases sb : V.mem b s
    · rw [ha.1 sa,hb.1 sb] at eq
      exact diff (ordered_inj (M := V) eq).1.symm
    · rw [ha.1 sa,hb.2 sb] at eq
      exact sb ((ordered_inj (M := V) eq).2 ▸ sa)
    · rw [ha.2 sa,hb.1 sb] at eq
      exact sa ((ordered_inj (M := V) eq).2.symm ▸ sb)
    rw [ha.2 sa,hb.2 sb] at eq
    exact diff (ordered_inj (M := V) eq).1
  intro i mi h
  have n := fun m => dis i m h
  exact ((sl _ mi).2 n).trans ((sr _ mi).2 n).symm

end
end IU11121.Spectra
