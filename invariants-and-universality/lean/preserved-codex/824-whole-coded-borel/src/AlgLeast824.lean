import AlgMachine824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {p u v x y z D : M.obj}
include h

theorem split_affine (d : affine M true D) :
    ∀ i, nat M i → ∃ n, nat M n ∧ (i = M.app D n ∨ i = M.succ (M.app D n)) := by
  let f := someQ (both (.mem 0 2) (Run.F.fetch 3 0 (either (.eq 2 0) (Path.F.inc 0 2))))
  refine h.omega_induction _ f (push M.omega fun _ => D) ?_
    ⟨_,h.zero_nat,.inl d.2.1.symm⟩ ?_
  · intro i
    simp only [f,some_ok,both_ok,mem_ok,Run.F.fetch,cell_ok _ h,push,either_ok,eq_ok,Path.F.inc_ok h _]
    apply exists_congr
    intro a
    refine and_congr_right fun na => ?_
    simp only [h.cell_app d.1 na,Run.F.exists_at]
  · rintro i _ ⟨n,nn,rfl|rfl⟩
    · exact ⟨_,nn,.inr rfl⟩
    exact ⟨_,h.succ_nat nn,.inl (d.2.2 n nn).symm⟩

/-- Specialize the dispatch program to two arbitrary internal oracle programs.
All original program counters, including exits, are relocated internally. -/
theorem weave_least (d : affine M true D) (w : weave M D x y z)
    (ru : real M u) (a : tle M x u) (b : tle M y u) : tle M z u := by
  obtain ⟨k,o,g,j,r,nk,mo,mg,mj,mr,s⟩ := a
  obtain ⟨l,O,G,J,R,nl,mO,mG,mJ,mR,t⟩ := b
  let p : Program M := ⟨k,o,g,j,r⟩
  let q : Program M := ⟨l,O,G,J,R⟩
  have a : program p := ⟨nk,mo,mg,mj,mr⟩
  have b : program q := ⟨nl,mO,mG,mJ,mR⟩
  obtain ⟨f,A,B,m,e,c,v⟩ := fork_exists h a b
  refine ⟨_,_,_,_,_,m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2,?_⟩
  intro i ni
  obtain ⟨n,nn,rfl|rfl⟩ := split_affine h d i ni
  · have start := halves h m ru e d false nn
    have branch := read_dec h e.1 start
    have arr := reload h m ru e.2.2.2.1 e.2.2.2.2.1 (c.1.2 _ h.zero_nat).1 nn branch
    exact dispatch h m ru c arr (x := x) (z := z) (s n nn) (w.2.1 n nn).symm
  · have start := halves h m ru e d true nn
    have branch := read_dec h e.2.1 (read_take h e.1 h.zero_nat start)
    have arr := reload h m ru e.2.2.2.2.2.1 e.2.2.2.2.2.2 (v.1.2 _ h.zero_nat).1 nn branch
    exact dispatch h m ru v arr (x := y) (z := z) (t n nn) (w.2.2 n nn).symm

theorem degree_join (rx : real M x) (ry : real M y) :
    ∃ z, real M z ∧ tle M x z ∧ tle M y z ∧
      ∀ u, real M u → tle M x u → tle M y u → tle M z u := by
  obtain ⟨D,d⟩ := affine_exists h true
  obtain ⟨z,w⟩ := weave_exists h d rx ry
  obtain ⟨a,b⟩ := weave_projections h d w
  exact ⟨z,w.1,a,b,fun _ => weave_least h d w⟩

theorem weave_ideal (d : affine M true D) (w : weave M D x y z)
    (rx : real M x) (ry : real M y) (g : ideal M p v) :
    I M p v z ↔ I M p v x ∧ I M p v y := by
  obtain ⟨a,b⟩ := weave_projections h d w
  constructor
  · exact fun t => ⟨g.2.1 _ _ rx w.1 a t,g.2.1 _ _ ry w.1 b t⟩
  · rintro ⟨s,t⟩
    obtain ⟨u,ru,m,j,k⟩ := g.2.2 _ _ rx ry s t
    exact g.2.1 _ _ w.1 ru (weave_least h d w ru j k) m

theorem across_weave (d : affine M true D) (w : weave M D x y z)
    (rx : real M x) (ry : real M y) (g : ∀ r, real M r → ideal M p r) :
    across M p v z ↔ across M p v x ∧ across M p v y := by
  constructor
  · exact fun u => ⟨fun i ri t => ((weave_ideal h d w rx ry (g i ri)).mp (u i ri t)).1,
      fun i ri t => ((weave_ideal h d w rx ry (g i ri)).mp (u i ri t)).2⟩
  · exact fun ⟨a,b⟩ i ri t => (weave_ideal h d w rx ry (g i ri)).mpr ⟨a i ri t,b i ri t⟩
end Brief824.Degree
