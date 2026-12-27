import IU4102ObserverRequirements
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A : V}

/-- A full internal word cylinder contained in the legal starting region. -/
theorem MoveIndex.startingWord (H : ZF V) (index : MoveIndex w J) (hw : omega w)
    (zw : z ∈ w) (zz : void z) (gs : strategy w s) (b : V) :
    ∃ x k, maps x w w ∧ k ∈ w ∧ ∀ y, SameWord x y k → TraceStart J s z b y := by
  have gz := emptyHistory zz w
  obtain ⟨m,zm⟩ := total gs (show history w z from ⟨z,zw,gz⟩)
  obtain ⟨i,iw,zi⟩ := hw.1.2 z zw
  obtain ⟨p,ap⟩ := appendExists H z z m
  have gp := appendMaps H gz zi (typed gs zm).2 ap
  obtain ⟨x,gx,tr⟩ := index.traceExists H hw gp ((omegaOrd H hw).1 i iw)
  obtain ⟨k,kw,cut⟩ := index.clopen H hw iw gp
  refine ⟨x,k,gx,kw,?_⟩
  intro y same _ n q zn aq
  have en := unique gs zn zm
  subst n
  exact (appendEq H ap aq) ▸ (cut x y same).mp tr

/-- Local category decision derived from internal determinacy.
The test set is arbitrary. The dense open sequence is a member
of the very same model as the payoff and the game strategies. -/
theorem localObserverDecision (H : ZF V) (hw : omega w) (ad : AD w) (A : V) :
    ∃ x k D, maps x w w ∧ k ∈ w ∧ RealTests w D ∧
      ((∀ y, maps y w w → SameWord x y k → Passes w D y → y ∈ A) ∨
       (∀ y, maps y w w → SameWord x y k → Passes w D y → y ∉ A)) := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨J,gJ,injJ⟩ := historyIndex H hw ad
  have index : MoveIndex w J := ⟨gJ,injJ⟩
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨U,e⟩ := sep H X (fun r => ∃ x, x ∈ A ∧ maps x w w ∧ TraceAgrees J r x)
    (ex (both (.mem 0 2) (both (mapsF 0 3 3) (traceAgreesF 4 1 0))))
    (push A (push w fun _ => J)) (by intro; simp only [exS,andS,sat,mapsS,traceAgreesS,push])
  obtain ⟨T,s,trn,gs,win⟩ := ad U (fun r h => (hX r).mp ((e r).mp h).1)
  obtain ⟨D,tests,read⟩ := index.tests H hw gs
  rcases win with first|second
  · obtain ⟨x,k,gx,kw,init⟩ := index.startingWord H hw zw zz gs z
    refine ⟨x,k,D,gx,kw,tests,.inl ?_⟩
    intro y gy eq pass
    obtain ⟨r,gr,run,tr⟩ := followTrace H hw zz trn gs ((read y gy).mp pass) (init y eq)
    have obey' : obey w T s r True := fun i iw it =>
      run i iw ⟨fun _ => rfl,fun _ => it.mpr trivial⟩
    obtain ⟨_,v,va,gv,tv⟩ := (e r).mp (first r gr obey')
    exact (index.traceUnique H hw gr gv gy tv tr) ▸ va
  · obtain ⟨x,k,gx,kw,init⟩ := index.startingWord H hw zw zz gs w
    refine ⟨x,k,D,gx,kw,tests,.inr ?_⟩
    intro y gy eq pass ya
    obtain ⟨r,gr,run,tr⟩ := followTrace H hw zz trn gs ((read y gy).mp pass) (init y eq)
    have obey' : obey w T s r False := fun i iw it =>
      run i iw ⟨fun h => (it.mp h).elim,fun eq => (zz z (eq ▸ zw)).elim⟩
    exact second r gr obey' ((e r).mpr ⟨(hX r).mpr gr,y,ya,gy,tr⟩)


end IU4102.Native
