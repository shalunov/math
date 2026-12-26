import IU844Roll
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D T G' I A r p i j n k l : M} {G : M → M → M → Prop}
set_option maxHeartbeats 21000000
set_option maxRecDepth 6200

def Pick (w b D T I : M) (G : M → M → M → Prop) (r i s l : M) : Prop :=
  (Even w i → App I s l) ∧
  ∀ n j k, App D n j → Succ j i → App s j k → Roll w b D T G n k r l

def SamplePlay (w b D T I : M) (G : M → M → M → Prop) (r p : M) : Prop :=
  Maps p w w ∧ Follows w I p True ∧
    ∀ n i j k l, App D n i → Succ i j → App p i k → App p j l → Roll w b D T G n k r l

def Samples (w c b D T I : M) (G : M → M → M → Prop) (P : M) : Prop :=
  Graph P c ∧ ∀ r p, App P r p → SamplePlay w b D T I G r p

theorem Source.pick (src : Source w c T G) (b D I : M) :
    Internal₄ (Pick w b D T I G) := by
  have dr : Internal₄ (Roll w b D T G) := src.defRoll b D
  intro α x y z u hx hy hz hu
  unfold Pick
  repeat' first | apply dr | apply FO.even | apply FO.succ | in_step

theorem Source.run (src : Source w c T G) (w' b D I : M) :
    Internal₂ (fun r => Run w' (Pick w b D T I G r) w') := by
  have dp : Internal₄ (Pick w b D T I G) := src.pick b D I
  intro α r p hr hp
  unfold Run
  repeat' first | apply dp | apply FO.maps | apply FO.pref | in_step

theorem Source.rule (src : Source w c T G) (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (tb : Two b) (win : Wins w A I True) (mr : Maps r w b) :
    Rule w (Pick w b D T I G r) := by
  intro i s hi ms
  obtain ⟨H,hh,mi⟩ := win.1
  rcases hd.parity zf hw hi with ⟨n,di⟩|⟨n,j,dj,sj⟩
  · have sh := (hh s).2 ⟨i,hi,ms⟩
    obtain ⟨l,il,un⟩ := mi.1.2 s sh
    have even := hd.even zf hw di
    refine ⟨l,⟨mi.2 s l sh il,fun _ => il,?_⟩,fun a h => un a (h.2.1 even)⟩
    intro _ _ _ app su _
    exact absurd even (hd.odd zf hw app su)
  · have hn := hd.1.1.domain dj
    obtain ⟨k,sk⟩ := ms.1.total sj.mem
    have kw := ms.2 j k sj.mem sk
    obtain ⟨l,hl⟩ := src.total zf hw hd tb hn kw mr
    have lw : l ∈ᵐ w := by
      obtain ⟨_,_,_,_,_,_,_,_,h⟩ := hl
      exact h.1
    refine ⟨l,⟨lw,fun e => absurd e (hd.odd zf hw dj sj),?_⟩,?_⟩
    · intro a x y dx sx sy
      obtain rfl := zf.succInject sj sx
      obtain rfl := hd.injective zf hw n a j dj dx
      obtain rfl := ms.1.unique sk sy
      exact hl
    · intro u h
      exact (h.2.2 n j k dj sj sk).unique hl src zf hw hd tb hn kw mr

theorem Source.samples (src : Source w c T G) (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (tb : Two b) (cb : FuncSpace w b c) (win : Wins w A I True) :
    ∃ P, Samples w c b D T I G P := by
  have d : Internal₂ (fun r => Run w (Pick w b D T I G r) w) := src.run w b D I
  have t : ∀ r, r ∈ᵐ c → ∃! p, Run w (Pick w b D T I G r) w p := by
    intro s hs
    have rule := src.rule zf hw hd tb win ((cb s).1 hs)
    obtain ⟨p,hp⟩ := rule.play zf hw (fun hi ht hk => src.pick b D I (FO.const _) hi ht hk)
    exact ⟨p,hp,fun _ h => rule.unique zf hw h hp⟩
  obtain ⟨P,gp,rep⟩ := zf.graphOf _ c d t
  refine ⟨P,gp,?_⟩
  intro r p app
  have run := ((rep r p).1 app).2
  refine ⟨run.1,?_,?_⟩
  · intro i hi turn s ms eq k ik
    obtain ⟨a,pa⟩ := run.1.1.total hi
    obtain ⟨_,_,mi⟩ := win.1
    obtain rfl := mi.1.unique ik ((run.2 i s a hi ms eq pa).1 (turn.mpr trivial))
    exact pa
  · intro n i j k l di sj pk pl
    have jw := run.1.1.domain pl
    obtain ⟨s,ms,eq⟩ := zf.initial run.1 (zf.natSub hw jw)
    exact (run.2 j s l jw ms eq pl).2 n i k di sj ((eq i sj.mem k).2 pk)

theorem SamplePlay.first {s u : M} (x : SamplePlay w b D T I G r p)
    (y : SamplePlay w b D T I G s u) (zf : ZF M) (hw : Omega w)
    (win : Wins w A I True) (hi : i ∈ᵐ w) (he : Even w i) (eq : PrefixEq p u i)
    (app : App p i k) : App u i k := by
  obtain ⟨v,mv,e⟩ := zf.initial x.1 (zf.natSub hw hi)
  obtain ⟨H,hh,mi⟩ := win.1
  obtain ⟨a,ia⟩ := mi.1.total ((hh v).2 ⟨i,hi,mv⟩)
  have turn : Even w i ↔ True := iff_true_intro he
  obtain rfl := x.1.1.unique app (x.2.1 i hi turn v mv e a ia)
  exact y.2.1 i hi turn v mv (e.trans eq) k ia

theorem SamplePlay.second {s u : M} (x : SamplePlay w b D T I G r p)
    (y : SamplePlay w b D T I G s u) (zf : ZF M) (hw : Omega w)
    (src : Source w c T G) (hd : DoubleRun w D) (tb : Two b) (ms : Maps s w b)
    (di : App D n i) (sj : Succ i j) (eq : PrefixEq p u j) (pk : App p i k)
    (pl : App p j l) (roll : Roll w b D T G n k s l) : App u j l := by
  have uk := (eq i sj.mem k).1 pk
  obtain ⟨a,ua⟩ := y.1.1.total (x.1.1.domain pl)
  have kw := x.1.2 i k (x.1.1.domain pk) pk
  have r' := y.2.2 n i j k a di sj uk ua
  exact r'.unique roll src zf hw hd tb (hd.1.1.domain di) kw ms ▸ ua

end IU844
