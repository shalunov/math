import NativeConflict1634
import Bundle16410

/-! There is no restriction on the size of the original alphabet.
We trim it only after taking a subfamily of the critical successor size. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

noncomputable section
variable {V : ZFCModel.{0}} {D X Y L N k K H : V.obj}

theorem critical_size (n : V.Next K H) (bad : ¬V.AtMost Y K) :
    ∃ D, V.sub D Y ∧ V.AtMost D H ∧ V.AtMost H D := by
  obtain ⟨a,o,e⟩ := V.laws.choice Y
  have sub : V.sub H a := by
    rcases ord_compare o n.1.1 with b|b
    · exact b
    exact (bad (IU16410.ZFCModel.trans (IU16410.small_of_equinum e) (next_low n b))).elim
  obtain ⟨f,m,j⟩ := IU16410.ZFCModel.trans (sub_bound sub) (sym_bound e)
  obtain ⟨D,u,sz⟩ := image_sub (F:=V.ev f) (fun v => (DF.const _ f).ev v) H Y
    (fun _ h => ev_mem m h)
  refine ⟨D,?_,sz,f,⟨m.1,?_⟩,j⟩
  · intro t ht
    obtain ⟨_,h,rfl⟩ := (u _).mp ht
    exact ev_mem m h
  · exact fun i hi => ⟨(u _).mpr ⟨_,hi,ev_map m hi⟩,(m.2 _ hi).2⟩

theorem bound_letters (iH : V.InfiniteCard H) (le : V.AtMost k H)
    (w : Words V X Y L N k) (s : V.sub D Y) (l : V.AtMost D H) :
    ∃ T, V.AtMost T H ∧ Words V T D L N k := by
  obtain ⟨T,z⟩ := V.defineSet X (fun x => ∃ i, V.mem i D ∧ V.atPair L i x) (by slots1634)
  have tx : V.sub T X := fun _ h => ((z _).mp h).1
  have get (R) (b : Width V X Y R k) : Width V T D R k := by
    intro i hi
    obtain ⟨A,a,m⟩ := b _ (s _ hi)
    obtain ⟨B,u⟩ := V.defineSet T (fun t => V.atPair R i t) (by slots1634)
    refine ⟨B,u,IU16410.ZFCModel.trans (sub_bound ?_) m⟩
    exact fun _ h => (a _).mpr ⟨tx _ ((u _).mp h).1,((u _).mp h).2⟩
  have pos := get _ w.pos
  refine ⟨T,?_,pos,get _ w.neg,fun _ h _ m => w.disj _ (s _ h) _ (tx _ m),?_⟩
  · apply cover_bound (r:=L) iH l
    · exact fun _ h => ((z _).mp h).2
    intro i hi B b
    obtain ⟨A,a,m⟩ := pos i hi
    have eq := V.laws.ext _ _ fun x => (b x).trans (a x).symm
    exact eq.symm ▸ IU16410.ZFCModel.trans m le
  · intro i j hi hj ne
    obtain ⟨x,hx,u,v⟩ := w.meet _ _ (s _ hi) (s _ hj) ne
    exact ⟨x,(z _).mpr ⟨hx,_,hi,u⟩,u,v⟩

theorem higher {x y : V.obj} (ik : V.InfiniteCard x) (n : V.Next x y) : V.InfiniteCard y :=
  ⟨n.1,.inr (ik.2.elim (fun e => e ▸ n.2.1) (fun h => n.1.1.1 _ n.2.1 _ h))⟩

theorem word_bound (ik : V.InfiniteCard k) (nk : V.Next k K) (nK : V.Next K H)
    (p : V.Equinum (V.power k) K) (q : V.Equinum (V.power K) H)
    (w : Words V X Y L N k) : V.AtMost Y K := by
  by_contra bad
  obtain ⟨D,s,l,b⟩ := critical_size nK bad
  have iK := higher ik nk
  have iH := higher iK nK
  have sub := nK.1.1.1 _ (nK.1.1.1 _ nK.2.1 _ nk.2.1)
  obtain ⟨T,u,h⟩ := bound_letters iH (sub_bound sub) w s l
  have v := word_bound_small ik iK p h (IU16410.ZFCModel.trans u (sym_bound q))
  exact smaller nK.1 nK.2.1 (IU16410.ZFCModel.trans b v)

theorem countable_words (v : Scale V) (w : Words V X Y L N V.omega) : V.AtMost Y V.omegaOne :=
  word_bound ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec V.laws.omegaTwo_spec v.first v.second w

theorem wide_words (v : Scale V) (w : Words V X Y L N V.omegaOne) : V.AtMost Y V.omegaTwo :=
  word_bound ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩ V.laws.omegaTwo_spec
    v.third.1 v.second v.third.2 w

end
end IU1634.Native
