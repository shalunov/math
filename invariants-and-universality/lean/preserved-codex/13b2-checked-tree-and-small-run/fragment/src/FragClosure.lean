import FragRun
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

theorem ChainRows.join (w : ChainRows V H f A g) :
    ∃ U, V.sub A U ∧ V.sub U H ∧ Count V U ∧ Closed V H f U := by
  obtain ⟨_,m⟩ := w.rows
  obtain ⟨r,t⟩ := V.relate V.omega H (V.env g)
    (fun e => ∃ a, V.atPair (e 2) (e 0) a ∧ V.mem (e 1) a) (by int16410)
  obtain ⟨U,d⟩ := V.cut H (push V.omega (V.env r))
    (fun e => ∃ i, V.mem i (e 1) ∧ V.atPair (e 2) i (e 0)) (by int16410)
  change ∀ z, V.mem z U ↔ V.mem z H ∧ ∃ i, V.mem i V.omega ∧ V.atPair r i z at d
  change V.Rel V.omega H r (fun i z => ∃ a, V.atPair g i a ∧ V.mem z a) at t
  have row (i) (hi : V.mem i V.omega) (z) (hz : V.mem z H) :
      V.atPair r i z ↔ V.mem z (V.app g i) :=
    (t.2 _ _ hi hz).trans ⟨fun ⟨_,h,k⟩ => (map_at m h).symm ▸ k,fun h => ⟨_,(m.2 _ hi).2,h⟩⟩
  have inside (i) (hi : V.mem i V.omega) : V.sub (V.app g i) U := by
    intro z hz
    have b := w.inside i hi z hz
    exact (d _).mpr ⟨b,i,hi,(row _ hi _ b).mpr hz⟩
  refine ⟨U,w.start ▸ inside _ V.laws.infinity.1.1,fun _ b => ((d _).mp b).1,?_,
    fun _ b => b,?_⟩
  · refine cover_bound (r := r) (omegaInf V) (V.refl_bound _)
      (fun _ hz => ((d _).mp hz).2) ?_
    intro i hi B l
    exact ZFCModel.trans (sub_bound (fun z hz => (row i hi z ((d _).mp ((l _).mp hz).1).1).mp
      ((l _).mp hz).2)) (w.small _ hi)
  · intro x y z hx hy hz b
    obtain ⟨u,i,hi,t⟩ := (d _).mp hx
    obtain ⟨v,j,hj,l⟩ := (d _).mp hy
    have ix := (row _ hi _ u).mp t
    have jy := (row _ hj _ v).mp l
    have step (n) (hn : V.mem n V.omega) (p : V.mem x (V.app g n)) (q : V.mem y (V.app g n)) :=
      inside _ (V.laws.infinity.1.2 _ hn) z ((w.next n hn).2 _ _ _ p q hz b)
    rcases V.omega_ord.2.2 _ _ hi hj with e|e|e
    · subst j
      exact step _ hi ix jy
    · exact step _ hj (w.increasing hi hj e _ ix) jy
    exact step _ hi ix (w.increasing hj hi e _ jy)

theorem closure (h : Rule V H f) (sub : V.sub A H) (c : Count V A) :
    ∃ U, V.sub A U ∧ V.sub U H ∧ Count V U ∧ Closed V H f U := by
  obtain ⟨_,w⟩ := sequence h sub c
  exact w.join

end IU13B2.Dyadic.Fragment
