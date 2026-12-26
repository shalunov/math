import IU822Merge
import IU822Normalize
import IU822Search
import IU822Opponent
import IU822State
namespace IU822Internal.Sim
open FirstOrder FirstOrder.Language Oracle StrategyCoding
universe u
variable {M : Type u} [L.Structure M]

abbrev Rel (M : Type u) := M → M → Prop

def after (P Q : Rel M) (i y : M) : Prop := ∃ t, P i t ∧ Q t y
def zip (P Q : Rel M) (i y : M) : Prop := ∃ a b, P i a ∧ Q i b ∧ pairCode a b y
def fstR (p a : M) : Prop := ∃ b, pairCode a b p
def sndR (p b : M) : Prop := ∃ a, pairCode a b p
def inc (i j : M) : Prop := nat i ∧ succ i j
def identity (i j : M) : Prop := nat i ∧ i = j
def advance (K O : Rel M) : Rel M :=
  zip (after (after K fstR) inc) (zip (after K sndR) O)

def move (s x : M) (who : Bool) (N K : Rel M) : Rel M :=
  if who then after K (lookup s) else after N (app x)

def halfStep (s x : M) (who : Bool) (N K : Rel M) : Rel M :=
  advance K (move s x who N K)

def fullStep (s x : M) (who : Bool) (N K : Rel M) : Rel M :=
  halfStep s x (!who) N (halfStep s x who N K)

/-- The primitive recursion step receives ⟨parameter,⟨round,state⟩⟩. -/
def stepN : Rel M := after sndR fstR
def stepK : Rel M := after sndR sndR

def against (s x z : M) (who : Bool) : Prop :=
  if who then followsI z s ∧ readsII z x else followsII z s ∧ readsI z x

theorem lookupIn (h : M ⊨ zf) {s w x : M} (hw : strategyCode s w)
    (hx : turingLe w x) : computes x (lookup s) := by
  obtain ⟨f,hf,pf,ef⟩ := hw.computes_lookup h
  exact ⟨f,hf.trans hx.2.2,pf,ef⟩

theorem advance_comp (h : M ⊨ zf) {x : M} {K O : Rel M}
    (hk : computes x K) (ho : computes x O) : computes x (advance K O) :=
  ((hk.comp h (first_computed h x)).comp h (succ_computed h x)).pair h
    ((hk.comp h (second_computed h x)).pair h ho)

theorem move_comp (h : M ⊨ zf) {s x : M} {N K : Rel M} (who : Bool)
    (hs : computes x (lookup s)) (hx : binary x)
    (hn : computes x N) (hk : computes x K) : computes x (move s x who N K) := by
  cases who
  · exact hn.comp h (oracle_computed h hx)
  · exact hk.comp h hs

theorem halfStep_comp (h : M ⊨ zf) {s x : M} {N K : Rel M} (who : Bool)
    (hs : computes x (lookup s)) (hx : binary x)
    (hn : computes x N) (hk : computes x K) : computes x (halfStep s x who N K) :=
  advance_comp h hk (move_comp h who hs hx hn hk)

theorem fullStep_comp (h : M ⊨ zf) {s x : M} (who : Bool)
    (hs : computes x (lookup s)) (hx : binary x) :
    computes x (fullStep s x who stepN stepK) := by
  have hn : computes x stepN := (second_computed h x).comp h (first_computed h x)
  have hk : computes x stepK := (second_computed h x).comp h (second_computed h x)
  exact halfStep_comp h (!who) hs hx hn (halfStep_comp h who hs hx hn hk)

theorem nextCode {K O : Rel M} {p i j k u a v l : M}
    (hk : K p k) (ho : O p a) (hij : succ i j)
    (hu : pairCode i u k) (hv : pairCode u a v) (hl : pairCode j v l) :
    advance K O p l :=
  ⟨j,v,⟨i,⟨k,hk,u,hu⟩,hu.1,hij⟩,⟨u,a,⟨k,hk,i,hu⟩,ho,hv⟩,hl⟩

theorem inputN {o i k l p : M} (hi : pairCode i k l) (hp : pairCode o l p) : stepN p i :=
  ⟨l,⟨o,hp⟩,k,hi⟩

theorem inputK {o i k l p : M} (hi : pairCode i k l) (hp : pairCode o l p) : stepK p k :=
  ⟨l,⟨o,hp⟩,i,hi⟩


theorem atEven (h : M ⊨ zf) {s x z n e k p : M} {who : Bool} {N K : Rel M}
    (hz : baire z) (hw : against s x z who) (he : add n n e)
    (hk : prefixCode z e k) (hnp : N p n) (hkp : K p k) :
    ∃ a, app z e a ∧ move s x who N K p a := by
  cases who
  · obtain ⟨j,hj,hv⟩ := hw.2 n he.nat.1
    have ej := zf_add_unique h hj he
    subst j
    obtain ⟨w,hω,g⟩ := hz
    obtain ⟨a,ha,_⟩ := g.2 e ((hω.mem_iff e).mpr he.nat.2.2)
    exact ⟨a,ha,n,hnp,(hv _).mp ha⟩
  · obtain ⟨j,b,a,hj,hb,hs,ha⟩ := hw.1 n he.nat.1
    have ej := zf_add_unique h hj he
    subst j
    obtain ⟨b',hb',henc⟩ := hk
    have eb := (zf_playPrefix h hz he.nat.2.2).unique hb hb'
    subst b'
    exact ⟨a,ha,k,hkp,b,henc,hs⟩

theorem atOdd (h : M ⊨ zf) {s x z n e o k p : M} {who : Bool} {N K : Rel M}
    (hz : baire z) (hw : against s x z who) (he : add n n e) (ho : succ e o)
    (hk : prefixCode z o k) (hnp : N p n) (hkp : K p k) :
    ∃ a, app z o a ∧ move s x (!who) N K p a := by
  cases who
  · obtain ⟨i,j,b,a,hi,hj,hb,hs,ha⟩ := hw.1 n he.nat.1
    have ei := zf_add_unique h hi he
    subst i
    have ej := zf_succ_unique h hj ho
    subst j
    obtain ⟨b',hb',henc⟩ := hk
    have eb := (zf_playPrefix h hz (he.nat.2.2.succ h ho)).unique hb hb'
    subst b'
    exact ⟨a,ha,k,hkp,b,henc,hs⟩
  · obtain ⟨i,j,hi,hj,hv⟩ := hw.2 n he.nat.1
    have ei := zf_add_unique h hi he
    subst i
    have ej := zf_succ_unique h hj ho
    subst j
    obtain ⟨w,hω,g⟩ := hz
    obtain ⟨a,ha,_⟩ := g.2 o ((hω.mem_iff o).mpr (he.nat.2.2.succ h ho))
    exact ⟨a,ha,n,hnp,(hv _).mp ha⟩

theorem halfCorrect (h : M ⊨ zf) {s x z n e o k p : M} {who : Bool} {N K : Rel M}
    (hz : baire z) (hw : against s x z who) (he : add n n e) (ho : succ e o)
    (hk : prefixCode z e k) (hnp : N p n) (hkp : K p k) :
    ∃ l, prefixCode z o l ∧ halfStep s x who N K p l := by
  obtain ⟨a,ha,hma⟩ := atEven h hz hw he hk hnp hkp
  obtain ⟨u,v,l,hu,hv,hl,hpl⟩ := prefixCode_step h hz ho hk ha
  exact ⟨l,hpl,nextCode hkp hma ho hu hv hl⟩

theorem fullCorrect (h : M ⊨ zf) {s x z n e o j k p : M} {who : Bool} {N K : Rel M}
    (hz : baire z) (hw : against s x z who) (he : add n n e) (ho : succ e o) (hj : succ o j)
    (hk : prefixCode z e k) (hnp : N p n) (hkp : K p k) :
    ∃ l, prefixCode z j l ∧ fullStep s x who N K p l := by
  obtain ⟨m,hm,hpm⟩ := halfCorrect h hz hw he ho hk hnp hkp
  obtain ⟨a,ha,hma⟩ := atOdd h hz hw he ho hm hnp hpm
  obtain ⟨u,v,l,hu,hv,hl,hpl⟩ := prefixCode_step h hz hj hm ha
  exact ⟨l,hpl,nextCode hpm hma hj hu hv hl⟩


open Code
def zbound (n : M) : Prop := ∀ o, zero o → mem o n ∨ o = n
def sbound (n : M) : Prop := ∀ a b, mem a n → succ a b → mem b n ∨ b = n

variable {α : Type}
theorem dzbound (n : α) :
    Expressible (M := M) (fun valuation => zbound (valuation n)) :=
  dall (dimp (dzero (.inr ())) (dor (dmem (.inr ()) (.inl n)) (deq (.inr ()) (.inl n))))

theorem dsbound (n : α) :
    Expressible (M := M) (fun valuation => sbound (valuation n)) :=
  dall (dall (dimp (dmem (.inl (.inr ())) (.inl (.inl n))) (dimp (dsucc (.inl (.inr ())) (.inr ())) (dor (dmem (.inr ()) (.inl (.inl n))) (deq (.inr ()) (.inl (.inl n)))))))


theorem zero_le (h : M ⊨ zf) {n : M} (hn : nat n) : zbound n := by
  have hdef : (Set.univ : Set M).Definable₁ L {n | zbound n} :=
    parameters (M := M) (n := 0) (k := 1) (dzbound (α := Fin 0 ⊕ Fin 1) (.inr 0)) Fin.elim0
  refine zf_induction h hdef ?_ ?_ n hn
  · exact fun _ he _ ho => .inr (zf_zero_unique h ho he)
  · exact fun _ _ _ ih hs o ho => .inl ((hs o).mpr (ih o ho))

theorem succ_le (h : M ⊨ zf) {n : M} (hn : nat n) : sbound n := by
  have hdef : (Set.univ : Set M).Definable₁ L {n | sbound n} :=
    parameters (M := M) (n := 0) (k := 1) (dsbound (α := Fin 0 ⊕ Fin 1) (.inr 0)) Fin.elim0
  refine zf_induction h hdef ?_ ?_ n hn
  · exact fun _ he a _ ha => (he a ha).elim
  · intro i j _ ih hs a b ha hb
    rcases (hs a).mp ha with ha | ha
    · exact .inl ((hs b).mpr (ih a b ha hb))
    · subst a
      exact .inr (zf_succ_unique h hb hs)

theorem recursion (h : M ⊨ zf) {s x z o f g n e p k : M} {who : Bool}
    (hz : baire z) (hw : against s x z who) (ho : zero o) (hf : app f o o)
    (hg : ∀ i v, app g i v ↔ fullStep s x who stepN stepK i v)
    (he : add n n e) (hp : pairCode o n p) (hk : prefixCode z e k) :
    precRun f g p k := by
  obtain ⟨w,d,t,hω,hd,gt,eq⟩ := zf_evenPrefixTrace h hz n he.nat.1
  have ho' := (hd o).mpr (zero_le h he.nat.1 o ho)
  have h0 := (eq o o o ho' (zf_add_zero h (zero.nat h ho) ho)).mpr (prefixCode_zero h hz ho)
  refine ⟨o,n,o,w,d,t,o,hp,ho,hω,hd,gt,hf,h0,(eq n e k hd.self he).mpr hk,?_⟩
  intro i hi
  have hin := he.nat.1.mem_nat h i hi
  obtain ⟨j,hj⟩ := zf_succ h i
  obtain ⟨a,ha⟩ := zf_add h hin hin
  obtain ⟨b,hb⟩ := zf_succ h a
  obtain ⟨c,hc⟩ := zf_succ h b
  obtain ⟨v,hv,_⟩ := prefixCode_total h hz ha.nat.2.2
  obtain ⟨l,hl⟩ := pairCode_total h hin hv.nat
  obtain ⟨q,hq⟩ := pairCode_total h hp.1 hl.2.2.1
  obtain ⟨v',hv',hs⟩ := fullCorrect h hz hw ha hb hc hv (inputN hl hq) (inputK hl hq)
  exact ⟨j,v,v',l,q,hj,(eq i a v ((hd i).mpr (.inl hi)) ha).mpr hv,
    (eq j c v' ((hd j).mpr (succ_le h he.nat.1 i j hi hj))
      (JoinProof.dbl_step h ha hj hb hc)).mpr hv',hl,hq,(hg q v').mpr hs⟩


theorem computeStates (h : M ⊨ zf) {s x z : M} {who : Bool}
    (hz : baire z) (hw : against s x z who)
    (hs : computes x (lookup s)) (hx : binary x) :
    ∃ K : Rel M, computes x K ∧ ∀ n e k, add n n e → prefixCode z e k → K n k := by
  obtain ⟨o,ho⟩ := zf_empty h
  have hno := zero.nat h ho
  obtain ⟨f,rf,pf,ef⟩ := const_computed h x hno
  obtain ⟨g,rg,pg,eg⟩ := fullStep_comp h who hs hx
  have hc := (column_computed h x hno).comp h (prec_computed h rf rg pf pg)
  refine ⟨_,hc,?_⟩
  intro n e k he hk
  obtain ⟨p,hp⟩ := pairCode_total h hno he.nat.1
  exact ⟨p,hp,recursion h hz hw ho ((ef o o).mpr ⟨hno,rfl⟩) eg he hp hk⟩

/-- Compute a decoded play relative to its opponent whenever that opponent
computes the winning strategy. Both code and trace are internal objects. -/
theorem simulate (h : M ⊨ zf) {s w x z y : M} {who : Bool}
    (hc : strategyCode s w) (hx : turingLe w x) (hz : baire z)
    (hw : against s x z who) (hy : decode z y) : turingLe y x := by
  have hk := lookupIn h hc hx
  have hx' := hx.2.1
  obtain ⟨K,hK,getK⟩ := computeStates h hz hw hk hx'
  have hN : computes x identity := id_computed h x
  have hE := move_comp h who hk hx' hN hK
  have hO := move_comp h (!who) hk hx' hN (halfStep_comp h who hk hx' hN hK)
  obtain ⟨a,b,hj⟩ := zf_split h hy.1
  have ag : ∀ i u v, app z i u → app z i v → u = v := by
    obtain ⟨_,_,g⟩ := hz
    exact fun _ _ _ => app_unique g
  apply hj.le h
  · refine hy.normalized_column h hx' hj.2.1 hE ?_
    intro n hn
    obtain ⟨e,o,he,_,reads⟩ := hj.2.2.2 n hn
    obtain ⟨k,hk,_⟩ := prefixCode_total h hz he.nat.2.2
    obtain ⟨u,hu,hm⟩ := atEven (N := identity) h hz hw he hk ⟨hn,rfl⟩ (getK n e k he hk)
    exact ⟨e,fun b => (reads b).1,fun _ h' => ag _ _ _ hu h' ▸ hm⟩
  · refine hy.normalized_column h hx' hj.2.2.1 hO ?_
    intro n hn
    obtain ⟨e,o,he,ho,reads⟩ := hj.2.2.2 n hn
    obtain ⟨k,hk,_⟩ := prefixCode_total h hz he.nat.2.2
    obtain ⟨l,hl,hk'⟩ := halfCorrect (N := identity) h hz hw he ho hk ⟨hn,rfl⟩ (getK n e k he hk)
    obtain ⟨u,hu,hm⟩ := atOdd (N := identity) h hz hw he ho hl ⟨hn,rfl⟩ hk'
    exact ⟨o,fun b => (reads b).2,fun _ h' => ag _ _ _ hu h' ▸ hm⟩

end IU822Internal.Sim
