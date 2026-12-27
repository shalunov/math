import IU4102ObserverRegularity
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A : V}

def ForcesTest (w J D i h m : V) : Prop :=
  m ∈ w ∧ ∀ p x, appendAt h i m p → maps x w w → TraceAgrees J p x → row D i x

def forcesTestF (w J D i h m : Nat) : F :=
  both (.mem m w) (.all (.all (.imp (appendAtF (h+2) (i+2) (m+2) 1)
    (.imp (mapsF 0 (w+2) (w+2)) (.imp (traceAgreesF (J+2) 1 0) (rowF (D+2) (i+2) 0))))))

theorem forcesTestS (s : Nat → V) (w J D i h m : Nat) :
    sat (forcesTestF w J D i h m) s ↔
      ForcesTest (s w) (s J) (s D) (s i) (s h) (s m) := by
  simp only [forcesTestF,ForcesTest,sat,andS,appendAtS,mapsS,traceAgreesS,rowS,push]

def MinForce (w J D i h m : V) : Prop :=
  ForcesTest w J D i h m ∧ ∀ n, n ∈ m → ¬ ForcesTest w J D i h n

def minForceF (w J D i h m : Nat) : F :=
  both (forcesTestF w J D i h m) (.all (.imp (.mem 0 (m+1))
    (.imp (forcesTestF (w+1) (J+1) (D+1) (i+1) (h+1) 0) .bot)))

theorem minForceS (s : Nat → V) (w J D i h m : Nat) :
    sat (minForceF w J D i h m) s ↔
      MinForce (s w) (s J) (s D) (s i) (s h) (s m) := by
  simp only [minForceF,MinForce,andS,forcesTestS,sat,Not,push]

theorem MoveIndex.canForce (H : ZF V) (index : MoveIndex w J) (hw : omega w)
    (iw : i ∈ w) (gh : maps h i w) (gx : maps x w w) (kw : k ∈ w) (ex : TraceAgrees J h x) :
    ∃ m, m ∈ w ∧ ∀ p y, appendAt h i m p → maps y w w →
      TraceAgrees J p y → SameWord x y k := by
  have ow := omegaOrd H hw
  obtain ⟨q,pq⟩ := pastExists H x k
  have gq := pastMaps gx (ow.1 k kw) pq
  obtain ⟨m,qm⟩ := total index.table (show history w q from ⟨k,kw,gq⟩)
  refine ⟨m,(typed index.table qm).2,?_⟩
  intro p y ap gy tp
  have ph := appendIsPast H gh ap
  have ty := tp.restrict (ordMember ow iw) ph
  intro n v nk
  obtain ⟨a,na⟩ := total gq nk
  have nx := ((valPast pq).mp na).2
  have ny : val y n a := by
    by_cases used : ∃ t b, MoveEntry J h t n b
    · obtain ⟨t,b,tb⟩ := used
      obtain ⟨v,nv⟩ := index.firstOfWrite H hw gh (ow.1 i iw) tb
      exact (unique gx (ex n v nv) nx) ▸ ty n v nv
    · exact tp n a ⟨i,⟨m,(appendRead H ap).mpr (.inr ⟨rfl,rfl⟩),.inl ⟨q,qm,na⟩⟩,
        fun t ti ⟨b,tb⟩ => used ⟨t,b,(movePrefix ph).mpr ⟨ti,tb⟩⟩⟩
  exact ⟨fun xv => (unique gx nx xv) ▸ ny,fun yv => (unique gy ny yv) ▸ nx⟩

theorem MoveIndex.forceStep (H : ZF V) (index : MoveIndex w J) (hw : omega w)
    (tests : RealTests w D) : stepFn (MinForce w J D) w w := by
  intro i iw h gh
  obtain ⟨U,iU⟩ := total tests iw
  obtain ⟨_,op,dense⟩ := (typed tests iU).2
  obtain ⟨x,gx,tx⟩ := index.traceExists H hw gh ((omegaOrd H hw).1 i iw)
  obtain ⟨k,kw,cut⟩ := index.clopen H hw iw gh
  obtain ⟨y,gy,same,yU⟩ := dense x k gx kw
  obtain ⟨l,lw,patch⟩ := op y yU
  obtain ⟨m,mw,force⟩ := index.canForce H hw iw gh gy lw ((cut x y same).mp tx)
  have ok : ForcesTest w J D i h m := ⟨mw,fun p r ap gr tr =>
    ⟨U,iU,patch r gr (force p r ap gr tr)⟩⟩
  obtain ⟨A,eA⟩ := sep H w (ForcesTest w J D i h) (forcesTestF 1 2 3 4 5 0)
    (push w (push J (push D (push i fun _ => h)))) (by intro; simp only [forcesTestS,push])
  obtain ⟨u,ua,least⟩ := H.2.1 A (fun no => no m ((eA m).mpr ⟨mw,ok⟩))
  obtain ⟨uw,good⟩ := (eA u).mp ua
  have s : MinForce w J D i h u :=
    ⟨good,fun n nu f => least n nu ((eA n).mpr ⟨f.1,f⟩)⟩
  refine ⟨u,uw,fun n nw => ⟨?_,fun eq => eq.symm ▸ s⟩⟩
  intro t
  rcases comparable H (omegaOrd H hw) nw uw with (nu|eq)|un
  · exact (s.2 n nu t.1).elim
  · exact eq
  · exact (t.2 u un s.1).elim

theorem passRealTests (H : ZF V) (hw : omega w) (ad : AD w) (tests : RealTests w D) :
    ∃ x, maps x w w ∧ Passes w D x := by
  obtain ⟨J,gJ,ij⟩ := historyIndex H hw ad
  have index : MoveIndex w J := ⟨gJ,ij⟩
  have ow := omegaOrd H hw
  obtain ⟨r,gr,run⟩ := play H ow (MinForce w J D) (minForceF 3 4 5 2 1 0)
    (push w (push J fun _ => D)) (by intros; simp only [minForceS,push])
    (index.forceStep H hw tests)
  obtain ⟨x,gx,tr⟩ := index.traceExists H hw gr (fun _ a => a)
  refine ⟨x,gx,?_⟩
  intro i iw
  obtain ⟨j,jw,ij⟩ := hw.1.2 i iw
  obtain ⟨h,ph⟩ := pastExists H r i
  obtain ⟨p,pp⟩ := pastExists H r j
  obtain ⟨m,im⟩ := total gr iw
  exact (run i iw h ph m im).1.2 p x (extendPastMove H gr ph iw hw im ij pp) gx
    (tr.restrict (ordMember ow jw) pp)


end IU4102.Native
