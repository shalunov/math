import IU4102ObserverWrite
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A : V}

theorem MoveIndex.firstOfWrite (H : ZF V) (index : MoveIndex w J) (hw : omega w)
    (gh : maps h d w) (dw : sub d w) (e : MoveEntry J h i n y) :
    ∃ u, EarliestEntry J h n u := by
  obtain ⟨D,g⟩ := sep H w (fun i => ∃ y, MoveEntry J h i n y)
    (ex (moveEntryF 2 3 1 4 0)) (push J (push h fun _ => n))
    (by intro; simp only [exS,moveEntryS,push])
  obtain ⟨k,kD,least⟩ := H.2.1 D (fun z => z i
    ((g i).mpr ⟨dw i (index.writeType H hw gh dw e).1,y,e⟩))
  obtain ⟨kw,u,ku⟩ := (g k).mp kD
  exact ⟨u,k,ku,fun j jk a => least j jk ((g j).mpr ⟨(omegaOrd H hw).1 k kw j jk,a⟩)⟩

theorem MoveIndex.traceExists (H : ZF V) (index : MoveIndex w J) (hw : omega w)
    (gh : maps h d w) (dw : sub d w) :
    ∃ x, maps x w w ∧ TraceAgrees J h x := by
  obtain ⟨z,zw,_⟩ := hw.1.1
  obtain ⟨x,gx,e⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (fun n y => EarliestEntry J h n y ∨ ((¬ ∃ u, EarliestEntry J h n u) ∧ y = z))
    (alt (earliestEntryF 2 3 1 0) (both (.imp (ex (earliestEntryF 3 4 2 0)) .bot) (.eq 0 4)))
    (push J (push h fun _ => z))
    (by intros; simp only [orS,andS,exS,sat,earliestEntryS,push,Not])
    (by
      intro n _
      by_cases ex : ∃ u, EarliestEntry J h n u
      · obtain ⟨u,ku⟩ := ex
        have uw : u ∈ w := by
          obtain ⟨i,ie,_⟩ := ku
          exact (index.writeType H hw gh dw ie).2.2
        exact ⟨u,uw,fun v => ⟨fun test => index.uniqueFirst H hw gh dw
          (test.resolve_right (fun bad => bad.1 ⟨u,ku⟩)) ku,fun eq => .inl (eq.symm ▸ ku)⟩⟩
      · exact ⟨z,zw,fun v => ⟨fun t => (t.resolve_left (fun e => ex ⟨v,e⟩)).2,
          fun eq => .inr ⟨ex,eq⟩⟩⟩)
  refine ⟨x,gx,fun n y ny => (e n y).mpr ⟨?_,.inl ny⟩⟩
  obtain ⟨i,ie,_⟩ := ny
  exact (index.writeType H hw gh dw ie).2.1

theorem MoveIndex.traceUnique (H : ZF V) (index : MoveIndex w J) (hw : omega w)
    (gr : maps r w w) (gx : maps x w w) (gy : maps y w w)
    (ex : TraceAgrees J r x) (ey : TraceAgrees J r y) : x = y := by
  apply graphValUnique H gx gy
  intro n a
  by_cases nw : n ∈ w
  · obtain ⟨m,nm⟩ := total gr nw
    have write : ∃ v, MoveEntry J r n n v := by
      by_cases exists' : ∃ v, WordEntry J m n v
      · obtain ⟨v,vh⟩ := exists'
        exact ⟨v,m,nm,.inl vh⟩
      · exact ⟨m,m,nm,.inr ⟨rfl,exists',rfl⟩⟩
    obtain ⟨v,vh⟩ := write
    obtain ⟨u,nu⟩ := index.firstOfWrite H hw gr (fun _ h => h) vh
    exact ⟨fun h => (unique gx (ex n u nu) h) ▸ ey n u nu,
      fun h => (unique gy (ey n u nu) h) ▸ ex n u nu⟩
  · exact ⟨fun h => (nw (typed gx h).1).elim,fun h => (nw (typed gy h).1).elim⟩

theorem movePrefix (pre : past h d p) : MoveEntry J p i n y ↔ i ∈ d ∧ MoveEntry J h i n y := by
  constructor
  · rintro ⟨m,im,e⟩
    exact ⟨((valPast pre).mp im).1,m,((valPast pre).mp im).2,e⟩
  · rintro ⟨id,m,im,e⟩
    exact ⟨m,(valPast pre).mpr ⟨id,im⟩,e⟩

theorem TraceAgrees.restrict (tr : TraceAgrees J h x) (od : ord d) (pre : past h d p) :
    TraceAgrees J p x := by
  rintro n y ⟨i,ie,mi⟩
  obtain ⟨id,ih⟩ := (movePrefix pre).mp ie
  exact tr n y ⟨i,ih,fun j ji ⟨u,ju⟩ => mi j ji ⟨u,(movePrefix pre).mpr ⟨od.1 i id j ji,ju⟩⟩⟩


end IU4102.Native
