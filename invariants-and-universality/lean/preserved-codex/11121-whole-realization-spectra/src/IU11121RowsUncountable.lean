import IU11121RowsAscend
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


theorem rising_sequence (cw : V.InfiniteCard w) (nw : V.Next w k) (mf : V.Map f k k) :
    ∃ g, V.Map g w k ∧ (∀ i, V.mem i w → V.mem w (V.app g i)) ∧
      ∀ i j, V.mem i w → V.mem j w → V.mem i j →
        V.mem (V.app g i) (V.app g j) ∧ V.mem (V.app f (V.app g i)) (V.app g j) := by
  have ck := next_inf cw nw
  obtain ⟨p,pr⟩ := V.cartesian w k
  obtain ⟨t,tp,ok,top⟩ := ascend_max V p w f
  have dom (i x) (e : V.atPair t i x) := (prod_mem (V := V) pr).mp (tp _ e)
  obtain ⟨r,hr⟩ := V.relate w k (V.env t) (fun a => V.atPair (a 2) (a 0) (a 1)) (by sets16410)
  suffices all : ∀ i, V.mem i w → ∃ x, V.mem x k ∧ V.atPair t i x by
    obtain ⟨g,mg,ev⟩ := select hr all
    exact ⟨g,mg,fun _ m => (ok.1 _ _ (ev _ m)).1,fun _ _ mi mj h =>
      let a := (ok.2 _ _ _ _ (ev _ mi) (ev _ mj)).2 h
      ⟨a.1,a.2 _ (mf.2 _ (mg.2 _ mi).1).2⟩⟩
  intro n mn
  by_contra bad
  obtain ⟨s,hs⟩ := V.cut w (V.env t) (fun a => ∀ x, ¬ V.atPair (a 1) (a 0) x) (by sets16410)
  obtain ⟨i,ms,first⟩ := V.laws.foundation s (nonempty_set ((hs n).mpr
    ⟨mn,fun x e => bad ⟨x,(dom _ _ e).2,e⟩⟩))
  obtain ⟨mi,none⟩ := (hs i).mp ms
  have prior (j) (mj : V.mem j i) : ∃ x, V.mem x k ∧ V.atPair t j x := by
    by_contra no
    exact first _ mj ((hs _).mpr ⟨cw.1.1.1 _ mi _ mj,fun x e => no ⟨x,(dom _ _ e).2,e⟩⟩)
  have inside (j x) (e : V.atPair t j x) : V.mem j i := by
    rcases cw.1.1.2.2 _ _ (dom _ _ e).1 mi with rfl|lt|gt
    · exact (none _ e).elim
    · exact lt
    obtain ⟨_,h⟩ := (ok.1 _ _ e).2 _ gt
    exact (none _ h).elim
  obtain ⟨d,hd⟩ := V.relate i k (V.env t) (fun a => V.atPair (a 2) (a 0) (a 1)) (by sets16410)
  obtain ⟨g,mg,ev⟩ := select hd prior
  obtain ⟨a,ma,bd⟩ := bounded_next cw nw (sub_bound (cw.1.1.1 _ mi)) mg
  obtain ⟨q,mq,val⟩ := composite mg mf
  obtain ⟨b,mb,up⟩ := bounded_next cw nw (sub_bound (cw.1.1.1 _ mi)) mq
  obtain ⟨c,mc,ac,bc⟩ := over_two ck ma mb
  obtain ⟨x,mx,wx,cx⟩ := over_two ck nw.2.1 mc
  have big : Ascend V w f (V.adjoin t (V.ordered i x)) := by
    apply ascend_add ok none (fun j m => (prior _ m).imp (fun _ e => e.2)) wx
    intro j y e
    have mj := inside _ _ e
    have eq : y = V.app g j := (ok.2 _ _ _ _ e (ev j mj)).1 rfl
    rw [eq]
    have xc := (ord_mem nw.1.1 mx).1 _ cx
    refine ⟨xc _ ((ord_mem nw.1.1 mc).1 _ ac _ (bd j mj)),?_⟩
    intro z h
    rw [← map_at mf h,← val j mj]
    exact xc _ ((ord_mem nw.1.1 mc).1 _ bc _ (up j mj))
  have eq := top _ (by
    intro z mz
    rcases (V.adjoin_iff _ _ _).mp mz with h|rfl
    · exact tp _ h
    exact (prod_mem (V := V) pr).mpr ⟨mi,mx⟩) big
    (fun _ m => (V.adjoin_iff _ _ _).mpr (.inl m))
  exact none x (eq ▸ (V.adjoin_iff t (V.ordered i x) _).mpr (.inr rfl))

end
end IU11121.Spectra.FreshRows
