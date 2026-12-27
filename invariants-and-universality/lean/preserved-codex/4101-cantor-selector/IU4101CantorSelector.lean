import IU823NoI
import IU632TraceP
import IU632Compose

/-! The relation-selection game needed by the local lift in §4.10.1.
The relation is an actual model set and need not be Borel. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU4101Cantor
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500

def Total (M : Model.{u}) (R : M.obj) :=
  ∀ x : Real M, ∃ y : Real M, M.atPair R x.v y.v

def Wins (M : Model.{u}) (R : M.obj) (s : Fn M) :=
  Inside s ∧ ∀ p q : Fn M, Inside p → Inside q →
    (∀ n, q n = s (cp (cp n (history p q n)) (p n))) →
    M.atPair R (input p q).v (witness q).v

private def Miss (M : Model.{u}) (R z : M.obj) :=
  ∃ f g, z = M.ordered f g ∧ Graph (val M f) f ∧ Graph (val M g) g ∧
    ¬ M.atPair R (input (val M f) (val M g)).v (witness (val M g)).v

private theorem dMissPair (R : M.obj) {p q : Γ → Fn M} (hp : FnV A p) (hq : FnV A q) :
    D A (fun a => ¬ M.atPair R (input (p a) (q a)).v (witness (q a)).v) := by
  unfold Sets.atPair input witness
  exact (((hp.stream hq).tape.v).ord hq.response.tape.v |>.mem (V.const R)).neg

private theorem game (R : M.obj) :
    ∃ W, (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) ∧
    ∀ p q : Fn M, Inside p → Inside q →
      ((∃ z, pairPlay p q z ∧ M.mem z W) ↔
        ¬ M.atPair R (input p q).v (witness q).v) := by
  let B := M.power (M.power (M.power M.omega))
  have d : D (base M) (Miss M R) := by
    unfold Miss
    repeat' first | with_reducible apply dMissPair R | fo6
  obtain ⟨W,e⟩ := sep (M.power (M.power B)) d
  refine ⟨W,fun z hz => ?_,fun p q hp hq => ⟨?_,?_⟩⟩
  · obtain ⟨f,g,eq,u,v,_⟩ := ((e _).mp hz).2
    exact ⟨_,_,f,g,u,v,eq⟩
  · rintro ⟨z,⟨u,v,hp,hq,rfl⟩,hz⟩
    obtain ⟨f,g,eq,hf,hg,b⟩ := ((e _).mp hz).2
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
    rwa [hp.fun_eq,hq.fun_eq] at b
  · intro b
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    refine ⟨_,⟨_,_,hf,hg,rfl⟩,(e _).mpr ⟨?_,f,g,rfl,by rwa [hf.fun_eq],
      by rwa [hg.fun_eq],by rwa [hf.fun_eq,hg.fun_eq]⟩⟩
    apply (M.power_spec _ _).mpr
    intro x hx
    have fB : M.mem f B := graph_bound hf
    have gB : M.mem g B := graph_bound hg
    rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;>
      apply (M.power_spec _ _).mpr <;> intro y hy <;>
      rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> assumption

/-- Actual AD gives one internal II strategy for any total relation on
the original internal Cantor real carrier. Fusion refutes player I. -/
theorem wins_total (ad : AD M) {R : M.obj} (full : Total M R) :
    ∃ s, Wins M R s := by
  obtain ⟨W,plays,h⟩ := game R
  rcases ad W plays with ⟨s,hs,w⟩|⟨s,hs,w⟩
  · obtain ⟨b,hb⟩ := full (Fusion.common s)
    have hv := bitIn b
    have g := (h _ _ (Fusion.first_in hs hv) (Fusion.second_in hs hv)).mp
      ((w _ _ (Fusion.first_in hs hv) (Fusion.second_in hs hv) (fun n => by simpa using Fusion.follows hs hv n)).mpr trivial)
    rw [Fusion.fused hs hv,Fusion.given hs b] at g
    exact (g hb).elim
  · refine ⟨s,hs,fun p q hp hq follows => ?_⟩
    apply Classical.byContradiction
    intro miss
    exact (w p q hp hq (fun n => by simpa using follows n)).mp ((h p q hp hq).mpr miss)

/-- A cylinder uses the binary interpretation of each entry of an
internal finite word. No external standardness of the word length. -/
def Fits (x : Real M) (w : N M) :=
  ∀ i, i < lo w → bit x i = IU823FO.bool (look w i)

def Agree (x y : Real M) (k : N M) :=
  ∀ i, i < k → bit x i = bit y i

def nextWord (s : Fn M) (n H w a : N M) :=
  put (put w a) (lo (s (cp (cp n H) a)))

def good (s : Fn M) (n H w : N M) (x : Real M) :=
  Fits x w → ∃ a, Fits x (nextWord s n H w a)

def goodAt (s : Fn M) (i : N M) (x : Real M) :=
  good s (lo i) (lo (hi i)) (hi (hi i)) x

def Good (s : Fn M) (x : Real M) := ∀ i, goodAt s i x

theorem fits_def {x : Γ → Real M} {w : Γ → N M} (dx : RV A x) (dw : Num A w) :
    D A (fun a => Fits (x a) (w a)) := by
  unfold Fits
  apply D.allN
  let i := Num.norm (V.last A)
  exact (Num.lt i dw.up.lo).imp (Num.eq (dx.up.bit.call i) (dw.up.look i).bool)

theorem agree_def {x y : Γ → Real M} {w : Γ → N M}
    (dx : RV A x) (dy : RV A y) (dw : Num A w) :
    D A (fun a => Agree (x a) (y a) (w a)) := by
  unfold Agree
  apply D.allN
  let i := Num.norm (V.last A)
  exact (Num.lt i dw.up).imp (Num.eq (dx.up.bit.call i) (dy.up.bit.call i))

theorem nextWord_def {s : Γ → Fn M} {n H w a : Γ → N M}
    (ds : FnV A s) (dn : Num A n) (dH : Num A H) (dw : Num A w) (da : Num A a) :
    Num A (fun t => nextWord (s t) (n t) (H t) (w t) (a t)) := by
  unfold nextWord
  exact (dw.put da).put (ds.call ((dn.cp dH).cp da)).lo

theorem goodAt_def {s : Γ → Fn M} {i : Γ → N M} {x : Γ → Real M}
    (ds : FnV A s) (di : Num A i) (dx : RV A x) :
    D A (fun t => goodAt (s t) (i t) (x t)) := by
  unfold goodAt good
  apply D.imp (fits_def dx di.hi.hi)
  apply D.exN
  exact fits_def dx.up (nextWord_def ds.up di.lo.up di.hi.lo.up di.hi.hi.up (Num.norm (V.last A)))

theorem good_def {s : Γ → Fn M} {x : Γ → Real M} (ds : FnV A s) (dx : RV A x) :
    D A (fun t => Good (s t) (x t)) := by
  unfold Good
  apply D.allN
  exact goodAt_def ds.up (Num.norm (V.last A)) dx.up

private theorem fits_of_pre {x : Real M} {w u : N M} (h : Pre w u) (v : Fits x u) :
    Fits x w := fun i hi => (v i (tll hi h.1)).trans (congrArg IU823FO.bool (h.2 i hi).symm)

private theorem fits_from_agree {x y : Real M} {w n : N M} (hw : lo w ≤ n)
    (eq : Agree x y n) : Fits x w ↔ Fits y w := by
  constructor
  · exact fun h i hi => (eq i (tll hi hw)).symm.trans (h i hi)
  · exact fun h i hi => (eq i (tll hi hw)).trans (h i hi)

private theorem wordFit (w : N M) : ∃ r : Real M, Fits r w := by
  let f : Fn M := look w
  have hf : Inside f := graph_exists ((Num.const w).look (Num.norm (V.root M)))
  exact ⟨tape f,fun i _ => hf.bit_tape i⟩

private theorem tabFit (x : Real M) (k : N M) : Fits x (tab k (bit x)) := by
  intro i h
  have hi : i < k := by simpa only [tab,lo_cp] using h
  rw [look_tab (bitIn x) hi,bit_bool]

private theorem twoFits {x y : Real M} {w : N M} (a : Fits x w) (b : Fits y w) :
    Agree x y (lo w) :=
  fun i hi => (a i hi).trans (b i hi).symm

private theorem copyFront {x : Real M} {w u : N M} (hw : Fits x w)
    (hu : Fits x u) (long : lo w < lo u) : Fits x (put w u) := by
  intro i hi
  have e : lo (put w u) = lo u := by unfold put stop; simp [long]
  have iu : i < lo u := by rwa [e] at hi
  rw [look_put hi]
  split
  · rename_i ii; exact hw i ii
  · exact hu i iu

/-- Each history condition is open in the true internal cylinder base. -/
theorem goodAt_open (s : Fn M) (i : N M) {x : Real M} (h : goodAt s i x) :
    ∃ w, Fits x w ∧ ∀ y, Fits y w → goodAt s i y := by
  let n := lo i
  let H := lo (hi i)
  let w := hi (hi i)
  change good s n H w x at h
  by_cases hw : Fits x w
  · obtain ⟨a,ha⟩ := h hw
    exact ⟨nextWord s n H w a,ha,fun y hy _ => ⟨a,hy⟩⟩
  · let u := tab (lo w) (bit x)
    refine ⟨u,tabFit x _,?_⟩
    intro y hy v
    have e : lo w ≤ lo u := by simp only [u,tab,lo_cp]; exact IU823FO.refl _
    exact (hw ((fits_from_agree e (twoFits (tabFit x _) hy)).mpr v)).elim

/-- Each history condition is dense: refine any genuine cylinder rather
than merely proving that one successful opponent move exists. -/
theorem goodAt_dense (s : Fn M) (i u : N M) :
    ∃ x : Real M, Fits x u ∧ goodAt s i x := by
  let n := lo i
  let H := lo (hi i)
  let w := hi (hi i)
  obtain ⟨x,hx⟩ := wordFit u
  by_cases hw : Fits x w
  · let k := S (cp (lo w) (lo u))
    let a := tab k (bit x)
    have long : lo w < lo a := by
      unfold a tab k; rw [lo_cp]; exact ltS.mpr (cpL _ _)
    have uu : lo u ≤ lo a := by
      unfold a tab k; rw [lo_cp]; exact ll (cpR _ _) (le_of_lt (next _))
    have front := copyFront hw (tabFit x k) long
    have len : lo (put w a) = lo a := by unfold put stop; simp [long]
    obtain ⟨y,hy⟩ := wordFit (nextWord s n H w a)
    have yp : Fits y (put w a) := fits_of_pre (prePut _ _) hy
    have uy : Fits y u := (fits_from_agree (len.symm ▸ uu) (twoFits front yp)).mp hx
    exact ⟨y,uy,fun _ => ⟨a,hy⟩⟩
  · exact ⟨x,hx,fun h => (hw h).elim⟩

private def nextChoice (s : Fn M) (n H w : N M) (x : Real M) : N M :=
  pick 0 (TraceP.Least (fun a => Fits x (nextWord s n H w a)))

private theorem nextChoice_def {s : Γ → Fn M} {n H w : Γ → N M} {x : Γ → Real M}
    (ds : FnV A s) (dn : Num A n) (dH : Num A H) (dw : Num A w) (dx : RV A x) :
    Num A (fun t => nextChoice (s t) (n t) (H t) (w t) (x t)) := by
  unfold nextChoice
  apply Num.pick
  unfold TraceP.Least
  let a := Num.norm (V.last A)
  apply D.and (fits_def dx.up (nextWord_def ds.up dn.up dH.up dw.up a))
  apply D.allN
  let b := Num.norm (V.last A.up)
  exact (Num.lt b a.up).imp (fits_def dx.up.up
    (nextWord_def ds.up.up dn.up.up dH.up.up dw.up.up b)).neg

private theorem nextChoice_spec {s : Fn M} (hs : Inside s) {n H w : N M} {x : Real M}
    (h : ∃ a, Fits x (nextWord s n H w a)) :
    TraceP.Least (fun a => Fits x (nextWord s n H w a)) (nextChoice s n H w x) := by
  obtain ⟨a,e⟩ := TraceP.least_exists (p:=fun a => Fits x (nextWord s n H w a))
    (fits_def (RV.const x) (nextWord_def (FnV.fixed hs) (Num.const n) (Num.const H)
      (Num.const w) (Num.norm (V.root M)))) h
  have ee : nextChoice s n H w x = a :=
    pick_spec (p:=TraceP.Least (fun a => Fits x (nextWord s n H w a))) e
      (fun b v => anti (TraceP.Least.le v e.1) (TraceP.Least.le e v.1))
  rwa [ee]

private def ask (s : Fn M) (n H a : N M) := s (cp (cp n H) a)

private def advance (s : Fn M) (x : Real M) (n u : N M) :=
  let H := lo u
  let w := hi u
  let a := nextChoice s n H w x
  cp (cp H (cp a (ask s n H a))) (nextWord s n H w a)

private def state (s : Fn M) (x : Real M) := iter (cp 0 0) (advance s x)
private def rh (s : Fn M) (x : Real M) (n : N M) := lo (state s x n)
private def rwrd (s : Fn M) (x : Real M) (n : N M) := hi (state s x n)
private def playA (s : Fn M) (x : Real M) (n : N M) :=
  nextChoice s n (rh s x n) (rwrd s x n) x
private def playB (s : Fn M) (x : Real M) (n : N M) :=
  ask s n (rh s x n) (playA s x n)

private theorem ask_def {s : Γ → Fn M} {n H a : Γ → N M}
    (ds : FnV A s) (dn : Num A n) (dH : Num A H) (da : Num A a) :
    Num A (fun t => ask (s t) (n t) (H t) (a t)) :=
  ds.call ((dn.cp dH).cp da)

private theorem advance_def {s : Γ → Fn M} {x : Γ → Real M} {n u : Γ → N M}
    (ds : FnV A s) (dx : RV A x) (dn : Num A n) (du : Num A u) :
    Num A (fun t => advance (s t) (x t) (n t) (u t)) := by
  have d := nextChoice_def ds dn du.lo du.hi dx
  exact (du.lo.cp (d.cp (ask_def ds dn du.lo d))).cp (nextWord_def ds dn du.lo du.hi d)

private theorem state_def {s : Γ → Fn M} {x : Γ → Real M} {n : Γ → N M}
    (ds : FnV A s) (dx : RV A x) (dn : Num A n) :
    Num A (fun t => state (s t) (x t) (n t)) := by
  unfold state
  exact Num.iter (s:=fun t => advance (s t) (x t)) (Num.const _) dn
    (advance_def ds.up.up dx.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

private theorem playA_def {s : Γ → Fn M} {x : Γ → Real M} {n : Γ → N M}
    (ds : FnV A s) (dx : RV A x) (dn : Num A n) :
    Num A (fun t => playA (s t) (x t) (n t)) :=
  nextChoice_def ds dn (state_def ds dx dn).lo (state_def ds dx dn).hi dx

private theorem playB_def {s : Γ → Fn M} {x : Γ → Real M} {n : Γ → N M}
    (ds : FnV A s) (dx : RV A x) (dn : Num A n) :
    Num A (fun t => playB (s t) (x t) (n t)) :=
  ask_def ds dn (state_def ds dx dn).lo (playA_def ds dx dn)

private theorem step {s : Fn M} (hs : Inside s) (x : Real M) : Step (advance s x) :=
  fun dn du => advance_def (FnV.fixed hs) (RV.const x) dn du

private theorem state0 {s : Fn M} (hs : Inside s) (x : Real M) :
    state s x 0 = cp 0 0 := iter_zero _ (step hs x)

private theorem stateS {s : Fn M} (hs : Inside s) (x : Real M) (n : N M) :
    state s x (S n) = advance s x n (state s x n) := iter_succ _ (step hs x) _

private theorem hState {s : Fn M} (hs : Inside s) (x : Real M) (n : N M) :
    rh s x (S n) = cp (rh s x n) (cp (playA s x n) (playB s x n)) := by
  unfold rh; rw [stateS]; simp only [advance,lo_cp,playA,playB,rh,rwrd]
  exact hs

private theorem wState {s : Fn M} (hs : Inside s) (x : Real M) (n : N M) :
    rwrd s x (S n) = nextWord s n (rh s x n) (rwrd s x n) (playA s x n) := by
  unfold rwrd; rw [stateS]; simp only [advance,hi_cp,playA,rh,rwrd]
  exact hs

private theorem jGood {s : Fn M} {x : Real M} (hx : Good s x) (n H w : N M) :
    good s n H w x := by
  have h := hx (cp n (cp H w))
  simpa only [goodAt,lo_cp,hi_cp] using h

private theorem runFits {s : Fn M} (hs : Inside s) {x : Real M} (hx : Good s x) (n : N M) :
    Fits x (rwrd s x n) := by
  apply D.ind (r:=fun i => Fits x (rwrd s x i)) _ _ _ n
  · exact fits_def (RV.const x) (state_def (FnV.fixed hs) (RV.const x) (Num.norm (V.root M))).hi
  · unfold rwrd; rw [state0 hs x,hi_cp]; intro i hi
    rw [lo_zero] at hi
    exact (nlt (zle _) hi).elim
  · intro i hi
    rw [wState hs]
    exact (nextChoice_spec hs (jGood hx _ _ _ hi)).1

private theorem fromPlay {s : Fn M} (hs : Inside s) {x : Real M} (hx : Good s x) :
    Inside (playA s x) ∧ Inside (playB s x) ∧
    (∀ n, playB s x n = s (cp (cp n (history (playA s x) (playB s x) n)) (playA s x n))) ∧
    input (playA s x) (playB s x) = x := by
  have a : Inside (playA s x) :=
    graph_exists (playA_def (FnV.fixed hs) (RV.const x) (Num.norm (V.root M)))
  have b : Inside (playB s x) :=
    graph_exists (playB_def (FnV.fixed hs) (RV.const x) (Num.norm (V.root M)))
  have H : Inside (rh s x) :=
    graph_exists (state_def (FnV.fixed hs) (RV.const x) (Num.norm (V.root M))).lo
  have W : Inside (rwrd s x) :=
    graph_exists (state_def (FnV.fixed hs) (RV.const x) (Num.norm (V.root M))).hi
  have H0 : rh s x 0 = 0 := by unfold rh; rw [state0 hs,lo_cp]
  have W0 : rwrd s x 0 = 0 := by unfold rwrd; rw [state0 hs,hi_cp]
  have hcalc (n) := hist_calc a b H H0 (hState hs x) n
  have wcalc (n) := word_calc a b W W0 (by intro i; exact wState hs x i) n
  refine ⟨a,b,fun n => ?_,?_⟩
  · rw [hcalc]; rfl
  · apply Real.by_bit; intro i
    have le : i < lo (word (playA s x) (playB s x) (S i)) :=
      tll (next _) ((words a b).size _)
    rw [read_bit a b le,wcalc]
    exact (runFits hs hx _ i (wcalc (S i) ▸ le)).symm

/-- A single definable output on the simultaneous good-history domain. -/
def selected (s : Fn M) (x : Real M) := witness (playB s x)

private theorem selected_def {s : Γ → Fn M} {x : Γ → Real M} (ds : FnV A s) (dx : RV A x) :
    RV A (fun t => selected (s t) (x t)) := by
  unfold selected witness
  have h : FnV A (fun t => response (playB (s t) (x t))) :=
    (playB_def ds.up dx.up (Num.norm (V.last A))).hi
  exact h.tape

theorem selected_valid {s : Fn M} {R : M.obj} (h : Wins M R s) {x : Real M} (hx : Good s x) :
    M.atPair R x.v (selected s x).v := by
  obtain ⟨ha,hb,v,eq⟩ := fromPlay h.1 hx
  have e := h.2 _ _ ha hb v
  rwa [eq] at e

private def bump (s : Fn M) (n H w i u : N M) := cp u (lo (nextWord s n H w i))
private def scan (s : Fn M) (n H w : N M) := iter 0 (bump s n H w)

private theorem bump_def {s : Γ → Fn M} {n H w i u : Γ → N M}
    (ds : FnV A s) (dn : Num A n) (dH : Num A H) (dw : Num A w) (di : Num A i) (du : Num A u) :
    Num A (fun t => bump (s t) (n t) (H t) (w t) (i t) (u t)) :=
  du.cp (nextWord_def ds dn dH dw di).lo

private theorem scan_def {s : Γ → Fn M} {n H w k : Γ → N M}
    (ds : FnV A s) (dn : Num A n) (dH : Num A H) (dw : Num A w) (dk : Num A k) :
    Num A (fun t => scan (s t) (n t) (H t) (w t) (k t)) := by
  unfold scan
  exact Num.iter (s:=fun t => bump (s t) (n t) (H t) (w t)) (Num.const _) dk
    (bump_def ds.up.up dn.up.up dH.up.up dw.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

private theorem scanS {s : Fn M} (hs : Inside s) (n H w j : N M) :
    scan s n H w (S j) = cp (scan s n H w j) (lo (nextWord s n H w j)) :=
  iter_succ _ (fun i a => bump_def (FnV.fixed hs) (Num.const _) (Num.const _)
    (Num.const _) i a) _

private theorem scan_bound {s : Fn M} (hs : Inside s) (n H w j : N M) :
    ∀ i, i < j → lo (nextWord s n H w i) ≤ scan s n H w j := by
  apply D.ind (r:=fun k => ∀ i, i < k → lo (nextWord s n H w i) ≤ scan s n H w k) _ _ _ j
  · apply D.allN
    let i := Num.norm (V.last (base M))
    let k := (Num.norm (V.root M)).up
    have ds := FnV.fixed (A:=(base M).up) hs
    exact (Num.lt i k).imp ((nextWord_def ds (Num.const n) (Num.const H) (Num.const w) i).lo.le
      (scan_def ds (Num.const n) (Num.const H) (Num.const w) k))
  · exact fun i e => (lt0 i e).elim
  · intro j old i e
    rw [scanS hs]
    rcases ltS.mp e with same|lt
    · subst i; exact cpR _ _
    · exact ll (old i lt) (cpL _ _)

private theorem choice_stable {s : Fn M} (hs : Inside s) {x y : Real M} {n H w : N M}
    (has : ∃ a, Fits x (nextWord s n H w a))
    (same : Agree x y (scan s n H w (S (nextChoice s n H w x)))) :
    nextChoice s n H w y = nextChoice s n H w x := by
  let c := nextChoice s n H w x
  have le (i) (e : i < S c) := fits_from_agree (scan_bound hs n H w _ i e) same
  have e := nextChoice_spec hs has
  have hy : TraceP.Least (fun a => Fits y (nextWord s n H w a)) c :=
    ⟨(le c (next _)).mp e.1,fun i hi h => e.2 i hi ((le i (trans hi (next c))).mpr h)⟩
  exact pick_spec hy (fun _ other => anti (TraceP.Least.le other hy.1) (TraceP.Least.le hy other.1))

private def localNeed (s : Fn M) (x : Real M) (i m : N M) :=
  cp m (scan s i (rh s x i) (rwrd s x i) (S (playA s x i)))

private def quoteNeed (s : Fn M) (x : Real M) := iter 0 (localNeed s x)

private theorem localNeed_def {s : Γ → Fn M} {x : Γ → Real M} {i m : Γ → N M}
    (ds : FnV A s) (dx : RV A x) (di : Num A i) (dm : Num A m) :
    Num A (fun t => localNeed (s t) (x t) (i t) (m t)) :=
  dm.cp (scan_def ds di (state_def ds dx di).lo (state_def ds dx di).hi
    (playA_def ds dx di).s)

private theorem quoteNeed_def {s : Γ → Fn M} {x : Γ → Real M} {i : Γ → N M}
    (ds : FnV A s) (dx : RV A x) (di : Num A i) :
    Num A (fun t => quoteNeed (s t) (x t) (i t)) := by
  unfold quoteNeed
  exact Num.iter (s:=fun t => localNeed (s t) (x t)) (Num.const _) di
    (localNeed_def ds.up.up dx.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

private theorem quoteNeedS {s : Fn M} (hs : Inside s) (x : Real M) (i : N M) :
    quoteNeed s x (S i) = cp (quoteNeed s x i)
      (scan s i (rh s x i) (rwrd s x i) (S (playA s x i))) :=
  iter_succ _ (fun a b => localNeed_def (FnV.fixed hs) (RV.const x) a b) _

private theorem need_mono {s : Fn M} (hs : Inside s) (x : Real M) (j : N M) :
    ∀ i, i ≤ j → quoteNeed s x i ≤ quoteNeed s x j := by
  apply D.ind (r:=fun j => ∀ i, i ≤ j → quoteNeed s x i ≤ quoteNeed s x j) _ _ _ j
  · apply D.allN
    let i := Num.norm (V.last (base M))
    let j := (Num.norm (V.root M)).up
    exact (Num.le i j).imp ((quoteNeed_def (FnV.fixed hs) (RV.const x) i).le
      (quoteNeed_def (FnV.fixed hs) (RV.const x) j))
  · intro i hi
    rcases hi with e|h
    · subst i; exact IU823FO.refl _
    · exact (lt0 _ h).elim
  · intro j ih i le
    rcases le with e|h
    · subst i; exact IU823FO.refl _
    · rw [quoteNeedS hs]
      exact ll (ih _ (ltS.mp h)) (cpL _ _)

private theorem agree_mono {x y : Real M} {i j : N M} (h : i ≤ j) (v : Agree x y j) :
    Agree x y i := fun k hk => v k (tll hk h)

private theorem state_stable {s : Fn M} (hs : Inside s) {x : Real M} (hx : Good s x) (i : N M) :
    ∀ y : M.obj, Agree x (view M y) (quoteNeed s x i) → state s x i = state s (view M y) i := by
  apply D.ind (r:=fun i => ∀ y, Agree x (view M y) (quoteNeed s x i) →
      state s x i = state s (view M y) i) _ _ _ i
  · apply D.all
    let i := (Num.norm (V.root M)).up
    let dy := RV.view (V.last (base M))
    let dx := RV.const (A:=(base M).up) x
    let ds := FnV.fixed (A:=(base M).up) hs
    exact (agree_def dx dy (quoteNeed_def ds dx i)).imp ((state_def ds dx i).eq (state_def ds dy i))
  · intro y _; rw [state0 hs, state0 hs]
  · intro i ih y h
    rw [quoteNeedS hs] at h
    have same := ih y (agree_mono (cpL _ _) h)
    have hav := jGood hx i (rh s x i) (rwrd s x i) (runFits hs hx i)
    have eq := choice_stable hs hav (agree_mono (cpR _ _) h)
    rw [stateS hs,stateS hs]
    unfold advance
    dsimp only
    rw [←same]
    change cp (cp (rh s x i) (cp (playA s x i) (ask s i (rh s x i) (playA s x i))))
        (nextWord s i (rh s x i) (rwrd s x i) (playA s x i)) =
      cp (cp (rh s x i) (cp (nextChoice s i (rh s x i) (rwrd s x i) (view M y))
        (ask s i (rh s x i) (nextChoice s i (rh s x i) (rwrd s x i) (view M y)))))
        (nextWord s i (rh s x i) (rwrd s x i) (nextChoice s i (rh s x i) (rwrd s x i) (view M y)))
    rw [eq]
    rfl

private theorem playB_stable {s : Fn M} (hs : Inside s) {x y : Real M} (hx : Good s x) (i : N M)
    (h : Agree x y (quoteNeed s x (S i))) :
    playB s x i = playB s y i := by
  rw [quoteNeedS hs] at h
  have t := state_stable hs hx i y.v (by simpa only [view_eq] using agree_mono (cpL _ _) h)
  rw [view_eq] at t
  have a := choice_stable hs (jGood hx i _ _ (runFits hs hx i)) (agree_mono (cpR _ _) h)
  unfold playB playA rh rwrd
  rw [←t]
  exact congrArg (ask s i (lo (state s x i))) a.symm

theorem selected_continuous {s : Fn M} (hs : Inside s) {x : Real M} (hx : Good s x) (n : N M) :
    ∃ k, ∀ y, Agree x y k → Agree (selected s x) (selected s y) n := by
  refine ⟨quoteNeed s x n,fun y h i hi => ?_⟩
  have ib := playB_stable hs hx i (agree_mono (need_mono hs x n _ (Sle.mpr hi)) h)
  have hB (z : Real M) : Inside (playB s z) :=
    graph_exists (playB_def (FnV.fixed hs) (RV.const z) (Num.norm (V.root M)))
  unfold selected witness
  rw [(hB x).response.bit_tape,(hB y).response.bit_tape]
  unfold response
  rw [ib]

open InvariantsUniversality.Chapter6.InternalJ

private def TestSet (s : Fn M) (i : N M) (U : M.obj) :=
  ∀ x, M.mem x U ↔ M.mem x (cantor M) ∧ goodAt s i (view M x)

private def test (s : Fn M) (i : N M) := pick M.empty (TestSet s i)

private theorem test_spec {s : Fn M} (hs : Inside s) (i : N M) : TestSet s i (test s i) := by
  obtain ⟨U,e⟩ := sep (M:=M) (cantor M) (p:=fun x => goodAt s i (view M x))
    (goodAt_def (FnV.fixed hs) (Num.const i) (RV.view (V.root M)))
  have r := pick_spec (b:=M.empty) (p:=TestSet s i) e
    (fun y h => M.ext _ _ fun x => (h x).trans (e x).symm)
  rwa [test,r]

private theorem test_def {s : Γ → Fn M} {i : Γ → N M} (ds : FnV A s) (di : Num A i) :
    V A (fun t => test (s t) (i t)) := by
  unfold test
  apply V.pick (r:=fun t => TestSet (s t) (i t)) (V.const _)
  unfold TestSet
  apply D.all; apply D.iff
  · exact (V.last A.up).mem (V.last A).up
  apply D.and ((V.last A.up).mem (V.const _))
  exact goodAt_def ds.up.up di.up.up (RV.view (V.last A.up))

/-- Openness and density relative to the actual internal cylinder basis. -/
def DenseOpen (M : Model.{u}) (U : M.obj) :=
  M.sub U (cantor M) ∧
  (∀ x : Real M, M.mem x.v U →
    ∃ w, Fits x w ∧ ∀ y : Real M, Fits y w → M.mem y.v U) ∧
  ∀ w, ∃ x : Real M, Fits x w ∧ M.mem x.v U

private theorem test_denseOpen {s : Fn M} (hs : Inside s) (i : N M) :
    DenseOpen M (test s i) := by
  have h := test_spec hs i
  refine ⟨fun _ x => ((h _).mp x).1,?_,?_⟩
  · intro x hx
    have e := ((h _).mp hx).2
    rw [view_eq] at e
    obtain ⟨w,hx,all⟩ := goodAt_open s i e
    refine ⟨w,hx,fun y hy => (h _).mpr ⟨(M.power_spec _ _).mpr y.sub,?_⟩⟩
    rw [view_eq]; exact all y hy
  · intro w
    obtain ⟨x,hx,e⟩ := goodAt_dense s i w
    refine ⟨x,hx,(h _).mpr ⟨(M.power_spec _ _).mpr x.sub,?_⟩⟩
    rwa [view_eq]

/-- One internal omega-indexed graph supplies every dense open set, and
the actual domain is their exact intersection inside the Cantor object. -/
def CodedCore (M : Model.{u}) (D : M.obj) :=
  M.sub D (cantor M) ∧ ∃ U,
    graph M.mem U (fun n => M.mem n M.omega) (fun A => M.sub A (cantor M)) ∧
    (∀ i : N M, DenseOpen M (read M U i.v)) ∧
    ∀ x, M.mem x D ↔ M.mem x (cantor M) ∧ ∀ i : N M, M.mem x (read M U i.v)

private theorem core_exists {s : Fn M} (hs : Inside s) :
    ∃ D, CodedCore M D ∧
      ∀ x, M.mem x D ↔ M.mem x (cantor M) ∧ Good s (view M x) := by
  obtain ⟨D,hD⟩ := sep (M:=M) (cantor M) (p:=fun x => Good s (view M x))
    (good_def (FnV.fixed hs) (RV.view (V.root M)))
  obtain ⟨U,hU,e⟩ := graph_exists_on M.omega (B:=fun A => M.sub A (cantor M))
    (test_def (FnV.fixed hs) (Num.norm (V.root M))) (fun i _ => (test_denseOpen hs (asN M i)).1)
  have eq (i : N M) : read M U i.v = test s i := by
    simpa only [asN_v] using read_spec hU (e _ i.ok)
  refine ⟨D,⟨fun x h => ((hD x).mp h).1,U,hU,fun i => eq i ▸ test_denseOpen hs i,?_⟩,hD⟩
  intro x
  rw [hD]
  apply and_congr_right
  intro hx
  exact ⟨fun h i => eq i ▸ (test_spec hs i x).mpr ⟨hx,h i⟩,fun h i =>
    ((test_spec hs i x).mp (eq i ▸ h i)).2⟩

/-- Continuity of an actual internal graph relative to a domain, on the
binary source and target cylinder bases rather than on external reals. -/
def ContinuousGraph (M : Model.{u}) (D F : M.obj) :=
  ∀ x y : Real M, M.mem x.v D → app M.mem F x.v y.v → ∀ u, Fits y u →
    ∃ w, Fits x w ∧ ∀ z t : Real M, M.mem z.v D → app M.mem F z.v t.v → Fits z w → Fits t u

private theorem selectorFrom {s : Fn M} {R : M.obj} (h : Wins M R s) :
    ∃ D F, CodedCore M D ∧
      (∀ x, M.mem x D ↔ M.mem x (cantor M) ∧ Good s (view M x)) ∧
      graph M.mem F (fun x => M.mem x D) (fun y => M.mem y (cantor M)) ∧
      (∀ x y, app M.mem F x y → M.atPair R x y) ∧ ContinuousGraph M D F := by
  obtain ⟨D,c,dc⟩ := core_exists h.1
  obtain ⟨F,g,w⟩ := graph_exists_on D (B:=fun y => M.mem y (cantor M))
    (selected_def (FnV.fixed h.1) (RV.view (V.root M))).v
    (fun x _ => (M.power_spec _ _).mpr (selected s (view M x)).sub)
  have sel {x y : M.obj} (e : app M.mem F x y) : M.mem x D ∧ y = (selected s (view M x)).v := by
    have hx : M.mem x D := by
      obtain ⟨p,pm,r⟩ := e
      obtain ⟨a,b,xa,_,u⟩ := g.1 p pm
      exact (op_inj (((op_iff M _ _ _).mp u).symm.trans ((op_iff M _ _ _).mp r))).1 ▸ xa
    exact ⟨hx,(read_spec g e).symm.trans (read_spec g (w x hx))⟩
  refine ⟨D,F,c,dc,g,?_,?_⟩
  · intro x y e
    obtain ⟨hx,rfl⟩ := sel e
    have k := selected_valid h ((dc _).mp hx).2
    let r : Real M := ⟨x,(M.power_spec _ _).mp ((dc _).mp hx).1⟩
    have xv : (view M x).v = x := congrArg Real.v (view_eq r)
    rwa [xv] at k
  · intro x y _ e u hy
    obtain ⟨hx,v⟩ := sel e
    rw [view_eq] at v
    obtain rfl := Real.ext v
    have good := ((dc _).mp hx).2
    rw [view_eq] at good
    obtain ⟨k,all⟩ := selected_continuous h.1 good (lo u)
    refine ⟨tab k (bit x),tabFit _ _,fun z t _ zt hz => ?_⟩
    obtain ⟨_,e⟩ := sel zt
    rw [view_eq] at e
    obtain rfl := Real.ext e
    have az := twoFits (tabFit x k) hz
    have ak : Agree x z k := by simpa only [tab,lo_cp] using az
    exact (fits_from_agree (IU823FO.refl _) (all z ak)).mp hy

/-- A proper extension all of whose paths pass the indexed history test. -/
def SweepStep (s : Fn M) (i w u : N M) :=
  lo w < lo u ∧ Pre w u ∧
    ∀ y : M.obj, Fits (view M y) u → goodAt s i (view M y)

private theorem sweepStep_def {s : Γ → Fn M} {i w u : Γ → N M}
    (ds : FnV A s) (di : Num A i) (dw : Num A w) (du : Num A u) :
    D A (fun t => SweepStep (s t) (i t) (w t) (u t)) := by
  unfold SweepStep
  apply D.and (Num.lt dw.lo du.lo)
  apply D.and (D.pre dw du)
  apply D.all
  let dy := RV.view (V.last A)
  exact (fits_def dy du.up).imp (goodAt_def ds.up di.up dy)

private theorem sweepStep_exists (s : Fn M) (i w : N M) : ∃ u, SweepStep s i w u := by
  obtain ⟨x,hx,hpass⟩ := goodAt_dense s i w
  obtain ⟨v,hv,hall⟩ := goodAt_open s i hpass
  let k := S (cp (lo w) (lo v))
  let a := tab k (bit x)
  let u := put w a
  have long : lo w < lo a := by
    unfold a tab k; rw [lo_cp]; exact ltS.mpr (cpL _ _)
  have widen : lo v ≤ lo a := by
    unfold a tab k; rw [lo_cp]; exact ll (cpR _ _) (le_of_lt (next _))
  have len : lo u = lo a := by unfold u put stop; simp [long]
  have fit : Fits x u := copyFront hx (tabFit x k) long
  refine ⟨u,grow _ _,prePut _ _,fun y h => hall _ ?_⟩
  exact (fits_from_agree (len.symm ▸ widen) (twoFits fit h)).mp hv

private def sweepNext (s : Fn M) (i w : N M) :=
  pick 0 (TraceP.Least (SweepStep s i w))

private theorem sweepNext_def {s : Γ → Fn M} {i w : Γ → N M}
    (ds : FnV A s) (di : Num A i) (dw : Num A w) :
    Num A (fun t => sweepNext (s t) (i t) (w t)) := by
  unfold sweepNext
  apply Num.pick
  unfold TraceP.Least
  let u := Num.norm (V.last A)
  apply D.and (sweepStep_def ds.up di.up dw.up u)
  apply D.allN
  let v := Num.norm (V.last A.up)
  exact (Num.lt v u.up).imp (sweepStep_def ds.up.up di.up.up dw.up.up v).neg

private theorem sweepNext_spec {s : Fn M} (hs : Inside s) (i w : N M) :
    SweepStep s i w (sweepNext s i w) := by
  obtain ⟨a,e⟩ := TraceP.least_exists (p:=SweepStep s i w)
    (sweepStep_def (FnV.fixed hs) (Num.const i) (Num.const w) (Num.norm (V.root M)))
    (sweepStep_exists s i w)
  have r : sweepNext s i w = a := pick_spec e
    (fun _ h => anti (TraceP.Least.le h e.1) (TraceP.Least.le e h.1))
  rw [r]; exact e.1

private def sweep (s : Fn M) (w : N M) := iter w (sweepNext s)

private theorem sweepChain {s : Fn M} (hs : Inside s) (w : N M) : Chain (sweep s w) := by
  have step : Step (sweepNext s) := fun i w => sweepNext_def (FnV.fixed hs) i w
  refine ⟨graph_exists (Num.iter (s:=fun _ => sweepNext s) (Num.const w)
    (Num.norm (V.root M)) (step (Num.norm (V.last (base M))).up
      (Num.norm (V.last (base M).up)))),?_,?_⟩ <;>
    intro i <;> rw [sweep,iter_succ _ step]
  · exact (sweepNext_spec hs _ _).1
  · exact (sweepNext_spec hs _ _).2.1

/-- The intersection itself, not only the individual rows, is dense.
The fusion is an internal least-extension recursion. -/
theorem good_dense {s : Fn M} (hs : Inside s) (w : N M) :
    ∃ x : Real M, Fits x w ∧ Good s x := by
  let step : Step (sweepNext s) := fun i w => sweepNext_def (FnV.fixed hs) i w
  have C := sweepChain hs w
  have L : Inside (lim (sweep s w)) := by
    apply graph_exists
    exact (((FnV.fixed C.1).call (Num.norm (V.root M)).s).look (Num.norm (V.root M)))
  let x := tape (lim (sweep s w))
  have fit (n : N M) : Fits x (sweep s w n) := by
    intro i hi
    change bit (tape _) i = _
    rw [L.bit_tape i,C.readout hi]
  have h0 : sweep s w 0 = w := iter_zero _ step
  refine ⟨x,h0 ▸ fit 0,fun i => ?_⟩
  have h : Fits x (sweepNext s i (sweep s w i)) := by simpa [sweep,iter_succ _ step] using fit (S i)
  exact (view_eq x) ▸ (sweepNext_spec hs i (sweep s w i)).2.2 x.v (by rwa [view_eq])

/-- The certified domain, with an actual internal selector graph, is
also dense in all cylinders. -/
theorem select_total_cantor_dense (M : Model.{u}) (ad : AD M) {R : M.obj} (total : Total M R) :
    ∃ D F, CodedCore M D ∧ (∀ w, ∃ x : Real M, Fits x w ∧ M.mem x.v D) ∧
      graph M.mem F (fun x => M.mem x D) (fun y => M.mem y (cantor M)) ∧
      (∀ x y, app M.mem F x y → M.atPair R x y) ∧ ContinuousGraph M D F := by
  obtain ⟨s,h⟩ := wins_total ad total
  obtain ⟨D,F,c,dc,g,sel,cont⟩ := selectorFrom h
  refine ⟨D,F,c,?_,g,sel,cont⟩
  intro w
  obtain ⟨x,hx,hg⟩ := good_dense h.1 w
  exact ⟨x,hx,(dc _).mpr ⟨(M.power_spec _ _).mpr x.sub,by rwa [view_eq]⟩⟩

/-- Actual dense-Gδ selector without requiring the caller to use the
separately proved density of the intersection. -/
theorem select_total_cantor (M : Model.{u}) (ad : AD M) {R : M.obj} (total : Total M R) :
    ∃ D F, CodedCore M D ∧ graph M.mem F (fun x => M.mem x D) (fun y => M.mem y (cantor M)) ∧
      (∀ x y, app M.mem F x y → M.atPair R x y) ∧ ContinuousGraph M D F := by
  obtain ⟨D,F,c,_,g,sel,cont⟩ := select_total_cantor_dense M ad total
  exact ⟨D,F,c,g,sel,cont⟩

end IU4101Cantor
