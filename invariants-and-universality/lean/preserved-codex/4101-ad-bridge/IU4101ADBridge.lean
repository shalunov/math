import IU4101ADRecoding
open IU16410 IU823FO IU4101ADRecoding Classical
noncomputable section
namespace IU4101ADBridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := IU4101ADRecoding.membership M

private theorem divCode {i : Γ → N M} (d : Num A i) :
    Num A (fun a => div2 (i a)) := by
  unfold div2
  apply Num.iter (s:=fun _ => toggle) (Num.const _) d
  let k := Num.norm (V.last A.up)
  unfold toggle
  exact Num.cond (Num.eq k.hi (Num.const 0)) (k.lo.cp (Num.const _))
    (k.lo.s.cp (Num.const _))

private theorem evenCode {r : Γ → Fn M} (dr : FnV A r) :
    FnV A (fun a => evenMoves (r a)) := by
  let i := Num.norm (V.last A)
  exact dr.up.call (i.add i)
private theorem oddCode {r : Γ → Fn M} (dr : FnV A r) :
    FnV A (fun a => oddMoves (r a)) := by
  let i := Num.norm (V.last A)
  exact dr.up.call (i.add i).s

/-- The unique nominal pair of full model graphs corresponding to one
    raw interleaved graph. -/
def pairedGraph (f : M.obj) :=
  M.ordered (graphOf (evenMoves (val M f))) (graphOf (oddMoves (val M f)))

theorem pairedGraph_code {f : Γ → M.obj} (df : V A f) :
    V A (fun a => pairedGraph (f a)) :=
  (evenCode (FnV.rd df)).graph.ord (oddCode (FnV.rd df)).graph

theorem corresponding_pair {f : M.obj} (hf : NumericGraph M M.omega f) :
    pairPlay (evenMoves (val M f)) (oddMoves (val M f)) (pairedGraph f) := by
  have h : Inside (val M f) := ⟨_,(numeric_play_iff f).mp hf⟩
  exact ⟨_,_,(even_inside h).graph,(odd_inside h).graph,rfl⟩

theorem pair_code_matches {p q : Fn M} {z : M.obj} (hz : pairPlay p q z) :
    pairedGraph (graphOf (interleave p q)) = z := by
  obtain ⟨hg,e,f⟩ := merge_play hz
  obtain ⟨p',q',hp,hq,rfl⟩ := hz
  unfold pairedGraph
  rw [e,f,(Inside.graph ⟨p',hp⟩).eq hp,(Inside.graph ⟨q',hq⟩).eq hq]

/-- Genuine Separation into the bound for model function graphs pulls
    back an arbitrary internal set of permitted paired plays. -/
theorem actual_payoff_pullback (W : M.obj) :
    ∃ E : M.obj, (∀ f, M.mem f E → NumericGraph M M.omega f) ∧
      ∀ f, NumericGraph M M.omega f →
        (M.mem f E ↔ ∃ z,
          pairPlay (evenMoves (val M f)) (oddMoves (val M f)) z ∧ M.mem z W) := by
  let df := V.root M
  let dg := FnV.rd df
  let d := (D.graph dg df).and ((pairedGraph_code df).mem (V.const W))
  obtain ⟨E,e⟩ := sep (M.power (M.power (M.power M.omega))) d
  refine ⟨E,fun f h => (numeric_play_iff f).mpr ((e f).mp h).2.1,fun f hf => ?_⟩
  have g := (numeric_play_iff f).mp hf
  refine ⟨fun h => ⟨_,corresponding_pair hf,((e f).mp h).2.2⟩,?_⟩
  rintro ⟨z,⟨a,b,ha,hb,rfl⟩,h⟩
  apply (e f).mpr
  refine ⟨graph_bound g,g,?_⟩
  unfold pairedGraph
  have i : Inside (val M f) := ⟨f,g⟩
  rwa [(even_inside i).graph.eq ha,(odd_inside i).graph.eq hb]

/-- Pullback on the exact graphs of any pair of internally available
    numerical plays. -/
theorem actual_payoff_for_pair (W : M.obj) :
    ∃ E : M.obj, (∀ f, M.mem f E → NumericGraph M M.omega f) ∧
      ∀ p q : Fn M, Inside p → Inside q →
        (M.mem (graphOf (interleave p q)) E ↔ ∃ z, pairPlay p q z ∧ M.mem z W) := by
  obtain ⟨E,hd,hE⟩ := actual_payoff_pullback W
  refine ⟨E,hd,fun p q hp hq => ?_⟩
  let z := M.ordered (graphOf p) (graphOf q)
  have pair : pairPlay p q z := ⟨_,_,hp.graph,hq.graph,rfl⟩
  obtain ⟨hg,hp,hq⟩ := merge_play pair
  rw [hE _ hg,hp,hq]

/-- In any context a canonical finite literal graph is a first-order
    definable graph value of the same model. -/
theorem literalPrefix_code {r : Γ → Fn M} (dr : FnV A r) {n : Γ → N M} (dn : Num A n) :
    V A (fun a => literalPrefix (r a) (n a)) := by
  let good := fun a (G : M.obj) => ∀ z, M.mem z G ↔
    ∃ i : N M, i < n a ∧ z = M.ordered i.v (r a i).v
  have d : D A.up (fun a => good a.1 a.2) := by
    unfold good
    apply D.all
    apply D.iff
    · exact (V.last A.up).mem (V.last A).up
    apply D.exN
    let i := Num.norm (V.last A.up.up)
    refine (Num.lt i dn.up.up.up).and ?_
    exact (V.last A.up).up.eq (i.v.ord (dr.up.up.up.call i).v)
  have v (a : Γ) : good a (literalPrefix (r a) (n a)) :=
    literalPrefix_spec (dr.internal a) (n a)
  have e (a : Γ) (G : M.obj) : good a G ↔ G = literalPrefix (r a) (n a) :=
    ⟨fun h => M.ext _ _ (fun z => (h z).trans (v a z).symm),by rintro rfl; exact v a⟩
  exact V.spec d e


private def readRound (H n i : N M) := hi (backLeft H (cut (pred n) i))
private def playAtKeyI (k i : N M) :=
  let d := div2 i
  let t := readRound (hi k) (lo k) (lo d)
  if hi d = 0 then lo t else hi t
private def playAtKeyII (k i : N M) :=
  let n := lo (lo k)
  if i = ev n then hi k else playAtKeyI (lo k) i

def firstGraph (k : N M) := literalPrefix (playAtKeyI k) (ev (lo k))
def secondGraph (k : N M) := literalPrefix (playAtKeyII k) (S (ev (lo (lo k))))

private theorem readRoundCode {w n i : Γ → N M} (dw : Num A w) (dn : Num A n) (di : Num A i) :
    Num A (fun a => readRound (w a) (n a) (i a)) := by
  unfold readRound backLeft
  exact (Num.iter dw (dn.pred.cut di) (Num.norm (V.last A.up)).lo).hi

private theorem playAtKeyICode {k : Γ → N M} (dk : Num A k) :
    FnV A (fun a => playAtKeyI (k a)) := by
  let i := Num.norm (V.last A)
  let d := divCode i
  let t := readRoundCode dk.up.hi dk.up.lo d.lo
  exact Num.cond (d.hi.eq (Num.const 0)) t.lo t.hi

private theorem playAtKeyIICode {k : Γ → N M} (dk : Num A k) :
    FnV A (fun a => playAtKeyII (k a)) := by
  let i := Num.norm (V.last A)
  let n := dk.up.lo.lo
  exact Num.cond (i.eq (n.add n)) dk.up.hi ((playAtKeyICode dk.up.lo).call i)

theorem firstGraph_code {k : Γ → N M} (dk : Num A k) :
    V A (fun a => firstGraph (k a)) :=
  literalPrefix_code (playAtKeyICode dk) (dk.lo.add dk.lo)

theorem secondGraph_code {k : Γ → N M} (dk : Num A k) :
    V A (fun a => secondGraph (k a)) :=
  literalPrefix_code (playAtKeyIICode dk) (dk.lo.lo.add dk.lo.lo).s

private theorem half_prior {i n : N M} (h : i < ev n) : lo (div2 i) < n := by
  have aux (j : N M) (h : ev j < ev n) : j < n := by
    rcases split_lt j n with d|d
    · exact d
    · rcases d with rfl|d
      · exact (ir _ h).elim
      · exact (ir _ (IU823FO.trans (IU823FO.trans (next _) (evlt d)) h)).elim
  obtain ⟨j,rfl|rfl⟩ := parity i
  · rw [div_even,lo_cp]
    exact aux j h
  · rw [div_odd,lo_cp]
    exact aux j (IU823FO.trans (next _) h)

private theorem keyI_value {p q : Fn M} (hp : Inside p) (hq : Inside q) {n i : N M}
    (hi' : i < ev n) :
    playAtKeyI (cp n (history p q n)) i = interleave p q i := by
  have r := paired_history_read hp hq (half_prior hi')
  unfold playAtKeyI interleave readRound
  rw [lo_cp,hi_cp]
  dsimp only
  rw [r,lo_cp,hi_cp]

/-- Build the actual original first-player history graph directly from
    its numerical decision key, with an exact readback on valid plays. -/
theorem firstGraph_key {p q : Fn M} (hp : Inside p) (hq : Inside q) (n : N M) :
    firstGraph (cp n (history p q n)) = literalPrefix (interleave p q) (ev n) := by
  unfold firstGraph
  rw [lo_cp]
  let d := playAtKeyICode (A:=base M) (Num.const (cp n (history p q n)))
  exact (literalPrefix_eq_iff (d.internal M.empty) (interleave_inside hp hq) _).mpr
    (fun _ hi => keyI_value hp hq hi)

/-- The second-player key decodes the current first move as well. -/
theorem secondGraph_key {p q : Fn M} (hp : Inside p) (hq : Inside q) (n : N M) :
    secondGraph (cp (cp n (history p q n)) (p n)) = literalPrefix (interleave p q) (S (ev n)) := by
  unfold secondGraph
  rw [lo_cp,lo_cp]
  let d := playAtKeyIICode (A:=base M) (Num.const (cp (cp n (history p q n)) (p n)))
  apply (literalPrefix_eq_iff (d.internal M.empty) (interleave_inside hp hq) _).mpr
  intro i ei
  unfold playAtKeyII
  rw [lo_cp,lo_cp,hi_cp]
  rcases (ltS.mp ei) with rfl|lt
  · simp [interleave,div_even]
  · rw [ite_eq_right (ne_of_lt lt)]
    exact keyI_value hp hq lt

theorem literalPrefix_sub {r : Fn M} {f : M.obj} (hr : Graph r f) (n : N M) :
    IU4102.sub (literalPrefix r n) f := by
  intro z h
  obtain ⟨i,_,rfl⟩ := (literalPrefix_spec ⟨_,hr⟩ n _).mp h
  exact (hr _).mpr ⟨i,rfl⟩

theorem literalPrefix_graph (r : Fn M) (n : N M) :
    NumericGraph M n.v (literalPrefix r n) :=
  decoded_finite_graph M n _

/-- Any actual restricted finite graph in the old obey predicate is the
    canonical prefix, not just isomorphic to it. -/
theorem literalPrefix_unique {r : Fn M} {f h : M.obj} {n : N M}
    (hr : Graph r f) (hh : NumericGraph M n.v h) (ss : IU4102.sub h f) :
    h = literalPrefix r n := by
  apply M.ext
  intro z
  rw [literalPrefix_spec ⟨_,hr⟩]
  have vertex {i j : M.obj} (hij : M.atPair h i j) :
      M.mem i n.v ∧ ∃ k : N M, k.v = i ∧ (r k).v = j := by
    obtain ⟨a,b,aok,_,e⟩ := hh.1 _ hij
    obtain ⟨ea,_⟩ := op_inj ((pair_iff _ _ _).mp e)
    obtain ⟨k,ek⟩ := (hr _).mp (ss _ hij)
    obtain ⟨ki,kj⟩ := op_inj ek
    exact ⟨by rwa [ea],k,ki.symm,kj.symm⟩
  constructor
  · intro hz
    obtain ⟨i,j,_,_,e⟩ := hh.1 _ hz
    have e' := (pair_iff _ _ _).mp e
    have hij : M.atPair h i j := show M.mem (M.ordered i j) h from e' ▸ hz
    obtain ⟨hi,k,ki,kj⟩ := vertex hij
    exact ⟨k,show M.mem k.v n.v by rwa [ki],by rwa [ki,kj]⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨_,v⟩ := numeric_read hh hi
    have w := vertex ((v _).mpr rfl)
    obtain ⟨_,k,ki,kj⟩ := w
    have q : k = i := N.ext ki
    exact (v _).mpr (q ▸ kj)

def strategyI (s : M.obj) (k : N M) := asN M (read M s (firstGraph k))
def strategyII (s : M.obj) (k : N M) := asN M (read M s (secondGraph k))

theorem strategyI_inside (s : M.obj) : Inside (strategyI s) := by
  apply graph_exists
  exact Num.norm ((V.const s).rd (firstGraph_code (Num.norm (V.root M))))

theorem strategyII_inside (s : M.obj) : Inside (strategyII s) := by
  apply graph_exists
  exact Num.norm ((V.const s).rd (secondGraph_code (Num.norm (V.root M))))



def LegalHistory (M : Model.{u}) (h : M.obj) :=
  ∃ k : M.obj, M.mem k M.omega ∧ NumericGraph M k h

def RawStrategy (M : Model.{u}) (s : M.obj) :=
  IU4102.graph s (LegalHistory M) (IU4102.el M.omega)

private theorem answer_value {s h y : M.obj} (hs : RawStrategy M s)
    (hh : LegalHistory M h) (hy : IU4102.val s h y) :
    (asN M (read M s h)).v = y := by
  have hn : M.mem y M.omega := by
    obtain ⟨p,hm,hp⟩ := hy
    obtain ⟨a,b,_,br,ab⟩ := hs.1 p hm
    obtain ⟨_,e⟩ := op_inj (((pair_iff _ _ _).mp hp).symm.trans ((pair_iff _ _ _).mp ab))
    exact e.symm ▸ br
  obtain ⟨b,e⟩ := hs.2 h hh
  have eq := (e y).mp hy
  subst b
  have r : read M s h = y := pick_spec ((val_iff _ _ _).mp hy)
    (fun z hz => (e z).mp ((val_iff _ _ _).mpr hz))
  rw [r]
  exact congrArg N.v (asN_v (⟨y,hn⟩ : N M))

theorem obey_first {s T : M.obj} {p q : Fn M}
    (hs : RawStrategy M s) (ht : IU4102.turns M.omega T)
    (hp : Inside p) (hq : Inside q)
    (win : ∀ n : N M, p n = strategyI s (cp n (history p q n))) :
    IU4102.obey M.omega T s (graphOf (interleave p q)) True := by
  let r := interleave p q
  have gr := (interleave_inside hp hq).graph
  intro x hx turn h hh hsub y hy
  let k : N M := ⟨x,hx⟩
  have e := literalPrefix_unique (n:=k) gr hh hsub
  have parityK := (literal_turn_parity ht k).mp (turn.mpr True.intro)
  change IU4102.val (graphOf r) k.v y
  obtain ⟨i,ek|ek⟩ := parity k
  · rw [e,ek,←firstGraph_key hp hq] at hy
    have legal : LegalHistory M (firstGraph (cp i (history p q i))) :=
      ⟨(ev i).v,(ev i).ok,by rw [firstGraph_key hp hq]; exact literalPrefix_graph _ _⟩
    have v := (congrArg N.v (win i)).trans (answer_value hs legal hy)
    apply (val_iff _ _ _).mpr
    refine (gr _).mpr ⟨ev i,?_⟩
    rw [ek]
    change M.ordered (ev i).v y = M.ordered (ev i).v (r (ev i)).v
    simpa [r,interleave,div_even] using congrArg (M.ordered (ev i).v) v.symm
  · have ne : (1 : N M) ≠ 0 := sn (0 : N M)
    exact (ne (by simpa [Charged,ek,div_odd] using parityK)).elim

theorem obey_second {s T : M.obj} {p q : Fn M}
    (hs : RawStrategy M s) (ht : IU4102.turns M.omega T)
    (hp : Inside p) (hq : Inside q)
    (win : ∀ n : N M, q n = strategyII s (cp (cp n (history p q n)) (p n))) :
    IU4102.obey M.omega T s (graphOf (interleave p q)) False := by
  let r := interleave p q
  have gr := (interleave_inside hp hq).graph
  intro x hx turn h hh hsub y hy
  let k : N M := ⟨x,hx⟩
  have e := literalPrefix_unique (n:=k) gr hh hsub
  have parityK : ¬ Charged k := fun d => turn.mp ((literal_turn_parity ht k).mpr d)
  change IU4102.val (graphOf r) k.v y
  obtain ⟨i,ek|ek⟩ := parity k
  · exact (parityK (by simp [Charged,ek,div_even])).elim
  · rw [e,ek,←secondGraph_key hp hq] at hy
    have legal : LegalHistory M (secondGraph (cp (cp i (history p q i)) (p i))) :=
      ⟨(S (ev i)).v,(S (ev i)).ok,by rw [secondGraph_key hp hq]; exact literalPrefix_graph _ _⟩
    have v := (congrArg N.v (win i)).trans (answer_value hs legal hy)
    have ne : (1 : N M) ≠ 0 := sn (0 : N M)
    apply (val_iff _ _ _).mpr
    refine (gr _).mpr ⟨S (ev i),?_⟩
    rw [ek]
    change M.ordered (S (ev i)).v y = M.ordered (S (ev i)).v (r (S (ev i))).v
    simpa [r,interleave,div_odd,ne] using congrArg (M.ordered (S (ev i)).v) v.symm

/-- Literal old AD on the same argument's internal omega implies the
    authentic paired natural-game AD, with actual payoff and strategy
    sets and with the winning implication verified for every play. -/
theorem paired_AD_of_literal (M : Model.{u})
    (ad : @IU4102.AD M.obj (membership M) M.omega) : IU823FO.AD M := by
  intro W _
  obtain ⟨E,legal,e⟩ := actual_payoff_for_pair W
  obtain ⟨T,s,ht,hs,win⟩ := ad E legal
  rcases win with first|second
  · left
    refine ⟨strategyI s,strategyI_inside s,fun p q hp hq h => ⟨fun _ => trivial,fun _ => ?_⟩⟩
    apply (e p q hp hq).mp
    apply first _ ((numeric_play_iff _).mpr ((interleave_inside hp hq).graph.fun_eq.symm ▸
      (interleave_inside hp hq).graph))
    apply obey_first hs ht hp hq
    simpa only [ite_true] using h
  · right
    refine ⟨strategyII s,strategyII_inside s,fun p q hp hq h => ⟨fun z => ?_,False.elim⟩⟩
    have hpq := second _ ((numeric_play_iff _).mpr ((interleave_inside hp hq).graph.fun_eq.symm ▸
      (interleave_inside hp hq).graph)) (obey_second hs ht hp hq (by simpa only [ite_false] using h))
    exact hpq ((e p q hp hq).mpr z)


end IU4101ADBridge
