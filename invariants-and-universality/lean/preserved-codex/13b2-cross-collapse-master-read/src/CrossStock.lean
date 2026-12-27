import CrossWords
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open StemCode
variable (e : Inclusion M V) {A : Stock M} {s H t K p x y : M.obj}

theorem finite_up {S : M.obj} (h : FiniteSet M S) : FiniteSet V (e.j S) := by
  obtain ⟨n,hn,f,m,i,o⟩ := h
  refine ⟨_,e.natural ▸ (e.mem _ _).mpr hn,_,lift_map e m,lift_inj e m i,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := (e.members _ _).mp hz
  obtain ⟨x,hx,k⟩ := o _ hy
  exact ⟨_,(e.mem _ _).mpr hx,(lift_app e m hx).trans (congrArg _ k)⟩

theorem old_tags (A : Stock M) : Tags V V.omega (e.j (C M)) (e.j A.tags) := by
  rw [← e.natural]
  exact transferTags e A.table

theorem scope (a : PairOK A s H) : Scoped V (e.j (C M)) (e.j s) :=
  scoped_tags (old_tags e A) ((transferSub e _ _).mpr ((A.stemsets _).mp a.1).1)

theorem pair_up (B : Stock V) (a : PairOK A s H) : PairOK B (e.j s) (e.j H) := by
  obtain ⟨h,k⟩ := (A.stemsets _).mp a.1
  obtain ⟨u,v⟩ := (A.handsets _).mp a.2.1
  refine ⟨(B.stemsets _).mpr ⟨?_,finite_up e k⟩,(B.handsets _).mpr ⟨?_,finite_up e v⟩,
    widen_stem e (scope e a) ?_⟩
  · intro z hz
    obtain ⟨i,l,d,f,hi,hl,hd,hf,rfl⟩ := (old_tags e A z).mp ((transferSub e _ _).mpr h _ hz)
    exact (B.table _).mpr ⟨_,_,_,_,hi,hl,old_space e _ hd,old_space e _ hf,rfl⟩
  · exact fun _ h => old_space e _ ((transferSub e _ _).mpr u _ h)
  · rw [← e.natural]
    exact (transferStem e _ _ _).mpr a.2.2

theorem carrier_up (B : Stock V) (a : M.mem t A.Q) : V.mem (e.j t) B.Q := by
  obtain ⟨s,H,h,rfl⟩ := split_stock A a
  rw [e.ordered]
  exact (stock_pair _ _ _).mpr (pair_up e B h)

theorem tests_iff (a : PairOK A s H) (b : PairOK A t K) :
    Tests V V.omega (C V) (e.j s) (e.j t) (e.j x) (e.j y) ↔
    Tests M M.omega (C M) s t x y := by
  rw [widen_tests (scope e a) (scope e b) (old_space e),← e.natural]
  exact tests_absolute e _ _ _ _ _ _

theorem compare_up (a : PairOK A s H) (b : PairOK A t K) {J : M.obj}
    (c : Compare M M.omega (C M) p s J t K) :
    Compare V V.omega (C V) (e.j p) (e.j s) (e.j J) (e.j t) (e.j K) := by
  refine ⟨(transferSub e _ _).mpr c.1,(transferSub e _ _).mpr c.2.1,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp hz
  obtain ⟨y,hy,f,w⟩ := c.2.2 _ hx
  exact ⟨_,(FirstTrace.lift_real e _).mpr hy,(e.graph _ _ _).mpr f,(tests_iff e a b).mpr w⟩

end IU13B2.Dyadic.Cross
