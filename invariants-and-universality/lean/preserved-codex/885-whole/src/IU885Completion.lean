import IU885Dominate

/-! Null differences, and domination for the actual completed events. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open IU822Internal.Fair (Q)
variable {Q' p W ρ F R g C A x y B G D X Y Z U E c f μ ν : M}

theorem cut_cancel (u : IU845.UnitCut ωₘ x) (v : IU845.UnitCut ωₘ y)
    (s : IU845.CutSum ωₘ x y x) : IU845.EmptySet y := by
  by_contra ne
  obtain ⟨d,k,r⟩ := small_recip v ne
  have m : code (⟨1,d,k⟩ : Price M) ∈ₘ y := edge_iff.mp r
  have nz : ¬IU845.EmptySet x := by
    intro z
    rcases s with ⟨_,e⟩|⟨e,_⟩|⟨e,_⟩
    · exact ne (e.symm ▸ z)
    · exact ne e
    · exact e z
  obtain ⟨T,t⟩ := tally x d.val
  obtain ⟨l,b,a,i⟩ := approx_one k u t
  have z : code (⟨b,d,k⟩ : Price M) ∈ₘ x := by
    rcases a with rfl|a
    · obtain ⟨q,j,w⟩ := small_recip u nz
      exact price_down (t:=⟨1,q,j⟩) u (edge_iff.mp w)
        (show 0*q ≤ (1 : Amount M)*d by rw [zero_mul]; exact (1*d).nonneg)
    exact a
  exact l (price_down u (sum_mem s u z m)
    ((Q.le_same.mpr i).trans (Q.add_same b 1 k).2))

theorem cut_erase {z : M} (v : IU845.EmptySet y)
    (s : IU845.CutSum ωₘ x y z) : x = z := by
  rcases s with ⟨a,rfl⟩|⟨_,e⟩|⟨_,e,_⟩
  · exact (IU851.Join.host (model M)).emptyEq a v
  · exact e
  · exact (e v).elim

abbrev Complete (μ A x : M) := IU845.Completed ωₘ (power ωₘ) μ A x

theorem complete_mono {z : M} (l : IU845.FiniteLaw ωₘ μ Bor)
    (a : Complete μ A x) (b : Complete μ B z) (s : Sub A B) : Sub x z := by
  obtain ⟨_,_,_,_,_,p,_,e,_⟩ := a
  obtain ⟨_,_,_,_,_,_,q,_,f⟩ := b
  exact l.mono (IU851.Join.host (model M)) (IU851.Join.sameOmega (model M))
    e f (sub_trans p (sub_trans s q))

theorem complete_unique {z : M} (l : IU845.FiniteLaw ωₘ μ Bor)
    (a : Complete μ A x) (b : Complete μ A z) : x = z :=
  sub_antisymm (complete_mono l a b (sub_self _)) (complete_mono l b a (sub_self _))

theorem back_diff (j : MapOn G (power ωₘ) (power ωₘ))
    (u : Back G B X) (v : Back G D Y) (w : Back G E Z) (l : IU845.Diff D B E) :
    IU845.Diff Y X Z := by
  intro r
  constructor
  · intro h
    obtain ⟨_,s,t,a⟩ := (w r).mp h
    obtain ⟨b,c⟩ := (l _).mp a
    exact ⟨(back_read j v t).mpr b,fun g => c ((back_read j u t).mp g)⟩
  rintro ⟨h,g⟩
  obtain ⟨_,s,t,a⟩ := (v r).mp h
  exact (back_read j w t).mpr ((l _).mpr ⟨a,fun b => g ((back_read j u t).mpr b)⟩)

theorem completion_domination (h : RepresentativeLaw Q' p W ρ) (d : Ledger ρ C)
    (v : JointSeries C g F R) (j : MapOn G (power ωₘ) (power ωₘ))
    (t : ∀ x y, edge G x y → ReadBlocks R x y) (a : Law c f μ) (ad : AD M)
    (k : Complete μ A y) (b : Back G A U) : ∃ x, Complete ρ U x ∧ Twice x y := by
  have l := (a.fair ad).1.1
  have z := IU851.Join.host (model M)
  have o := IU851.Join.sameOmega (model M)
  obtain ⟨_,B,D,hb,hd,sb,sd,eb,ed⟩ := k
  obtain ⟨E,e⟩ := z.hasDiff D B
  have be := IU845.Borel.diff o hd hb z e
  obtain ⟨r,er⟩ := l.1.get be
  have empty := cut_cancel (l.1.pair eb).2 (l.1.pair er).2
    (IU845.Join.diffSplit l (sub_trans sb sd) e ed eb er)
  obtain ⟨X,bx⟩ := back G B
  obtain ⟨Y,by'⟩ := back G D
  obtain ⟨Z,bz⟩ := back G E
  have kx := pull_borel v j t hb bx
  have ky := pull_borel v j t hd by'
  obtain ⟨x,ex⟩ := h.law.1.get kx
  obtain ⟨y',ey⟩ := h.law.1.get ky
  obtain ⟨w,ew⟩ := h.law.1.get (pull_borel v j t be bz)
  have sw := (borel_domination h d v j t a ad er bz ew).empty (h.law.1.pair ew).2 empty
  have eq := cut_erase sw (IU845.Join.diffSplit h.law
    (back_sub j bx by' (sub_trans sb sd)) (back_diff j bx by' bz e) ey ex ew)
  subst y'
  exact ⟨x,⟨fun _ u => ((b _).mp u).1,X,Y,kx,ky,back_sub j bx b sb,back_sub j b by' sd,ex,ey⟩,
    borel_domination h d v j t a ad eb bx ex⟩

