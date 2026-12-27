import IU4101ThirdDigitBorel

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ChartLift IU4101FirstSuccessorAlphabet
open IU4101FirstSuccessorRecords IU4101FirstSuccessorRestriction IU4101ThirdAlphabet IU4101ThirdRecords
open IU4101DualSuccessorPlacement IU4101ThirdRestriction IU4101ThirdProfile IU4101ThirdTopPlacement IU4101MiddleLabel IU4101ThirdDigitBorel
open IU4101SymbolEqualityCircuit (kind kind_code)
open IU4101EdgeArithmetic (reply)
open Classical
noncomputable section
namespace IU4101ThirdAddressArithmetic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 23000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def DReply (d a b : N M) := look d (cp a b)

theorem reply_code {w a b : Γ → N M} (dw : Num A w) (da : Num A a) (db : Num A b) :
    IU823FO.D A (fun t => reply (w t) (a t) (b t)) :=
  (dw.look (da.cp db)).eq (Num.const 1)

theorem dreply_code {w a b : Γ → N M} (dw : Num A w) (da : Num A a) (db : Num A b) :
    Num A (fun t => DReply (w t) (a t) (b t)) :=
  dw.look (da.cp db)

def simLetter (d u p : N M) :=
  cp (kind p) (tab (lo u) (fun k => DReply d p (look u k)))

theorem sim_letter_code {d u p : Γ → N M} (dd : Num A d) (du : Num A u) (dp : Num A p) :
    Num A (fun t => simLetter (d t) (u t) (p t)) :=
  (kind_code dp).cp (du.lo.tab (show FnV A (fun t k => DReply (d t) (p t) (look (u t) k)) from
    dreply_code dd.up dp.up (du.up.look (Num.norm (V.last A)))))

def simWord (d u a : N M) :=
  tab (lo a) (fun k => simLetter d u (look a k))

theorem sim_word_code {d u a : Γ → N M} (dd : Num A d) (du : Num A u) (da : Num A a) :
    Num A (fun t => simWord (d t) (u t) (a t)) :=
  da.lo.tab (show FnV A (fun t k => simLetter (d t) (u t) (look (a t) k)) from
    sim_letter_code dd.up du.up (da.up.look (Num.norm (V.last A))))

def simPlaces (m u k : N M) :=
  tab (lo u) (fun b => if reply m k (look u b) then 1 else 0)

theorem sim_places_code {m u k : Γ → N M} (dm : Num A m) (du : Num A u) (dk : Num A k) :
    Num A (fun t => simPlaces (m t) (u t) (k t)) :=
  du.lo.tab (show FnV A (fun t b => if reply (m t) (k t) (look (u t) b) then 1 else 0) from
    Num.cond (reply_code dm.up dk.up (du.up.look (Num.norm (V.last A)))) (Num.const 1) (Num.const 0))

def simVisible (m u w j : N M) :=
  ∃ k : N M, k < lo u ∧ reply m (look u k) (lo (look w j))

theorem sim_visible_code {m u w j : Γ → N M} (dm : Num A m) (du : Num A u) (dw : Num A w)
    (dj : Num A j) : IU823FO.D A (fun t => simVisible (m t) (u t) (w t) (j t)) := by
  apply IU823FO.D.exN
  let k := Num.norm (V.last A)
  exact (k.lt du.up.lo).and (reply_code dm.up (du.up.look k) ((dw.up.look dj.up).lo))

def simStep (m u w j a : N M) :=
  if simVisible m u w j then IU4101SingleMatching.appendPair a j 0 else a

theorem sim_step_code {m u w j a : Γ → N M} (dm : Num A m) (du : Num A u) (dw : Num A w)
    (dj : Num A j) (da : Num A a) : Num A (fun t => simStep (m t) (u t) (w t) (j t) (a t)) :=
  Num.cond (sim_visible_code dm du dw dj) (IU4101SingleMatching.append_code da dj (Num.const 0)) da

def simPrefix (m u w : N M) := iter 0 (simStep m u w)

theorem sim_prefix_code {m u w n : Γ → N M} (dm : Num A m) (du : Num A u) (dw : Num A w)
    (dn : Num A n) : Num A (fun t => simPrefix (m t) (u t) (w t) (n t)) :=
  Num.iter (s:=fun t => simStep (m t) (u t) (w t)) (Num.const 0) dn
    (sim_step_code dm.up.up du.up.up dw.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

def simTrace (m u w : N M) := simPrefix m u w (lo w)

def simTriple (m d u a : N M) :=
  cp (simPlaces m u (lo a)) (cp (lo (hi a)) (simWord d u (hi (hi a))))

theorem sim_triple_code {m d u a : Γ → N M} (dm : Num A m) (dd : Num A d) (du : Num A u) (da : Num A a) :
    Num A (fun t => simTriple (m t) (d t) (u t) (a t)) :=
  (sim_places_code dm du da.lo).cp (da.hi.lo.cp (sim_word_code dd du da.hi.hi))

def simTriples (m d u w : N M) :=
  let t := simTrace m u w
  tab (lo t) (fun k => simTriple m d u (look w (lo (look t k))))

theorem sim_triples_code {m d u w : Γ → N M} (dm : Num A m) (dd : Num A d) (du : Num A u) (dw : Num A w) :
    Num A (fun t => simTriples (m t) (d t) (u t) (w t)) :=
  let s := sim_prefix_code dm du dw dw.lo
  s.lo.tab (show FnV A (fun t k => simTriple (m t) (d t) (u t) (look (w t) (lo (look (simTrace (m t) (u t) (w t)) k))))
    from sim_triple_code dm.up dd.up du.up (dw.up.look ((s.up.look (Num.norm (V.last A))).lo)))

def simAddress (m d rank a b : N M) :=
  let u := middleWord a
  fieldWord rank (lo a) (hi (label a)) (lo b)
    (cp (simWord d u (lo (hi b))) (simTriples m d u (hi (hi b))))

theorem sim_address_code {m d rank a b : Γ → N M} (dm : Num A m) (dd : Num A d)
    (dr : Num A rank) (da : Num A a) (db : Num A b) :
    Num A (fun t => simAddress (m t) (d t) (rank t) (a t) (b t)) :=
  let u := middle_word_code da
  field_word_code dr da.lo (label_code da).hi db.lo
    ((sim_word_code dd u db.hi.lo).cp (sim_triples_code dm dd u db.hi.hi))

def Good (z i j x : M.obj) (n m d : N M) :=
  ∀ a b : N M, a < n → b < n →
    (reply m a b ↔ symbolAt z i x a = symbolAt z i x b) ∧
      DReply d a b = rank2Digit (symbol2At z i j x a) (symbolAt z i x b)

theorem sim_letter_exact {z i j x : M.obj} {n m d u p : N M} (good : Good z i j x n m d)
    (un : u < n) (pn : p < n) :
    simLetter d u p = restrictLetter2 z i x (symbol2At z i j x p) u := by
  unfold simLetter restrictLetter2 vec2
  rw [top_tag]
  apply congrArg (cp (kind p))
  exact congrArg (tab _) (funext fun k => (good p (look u k) pn (llt (look_le_self _ _) un)).2)

theorem sim_word_exact {z i j x : M.obj} {n m d u b : N M} (good : Good z i j x n m d)
    (un : u < n) (bn : b < n) :
    simWord d u b = restrictWord2 z i j x u b :=
  congrArg (tab _) (funext fun k => sim_letter_exact good un (llt (look_le_self b k) bn))

theorem sim_places_exact {z i j x : M.obj} {n m d u k : N M} (good : Good z i j x n m d)
    (un : u < n) (kn : k < n) :
    simPlaces m u k = keyPlaces2 z i x u k := by
  unfold simPlaces keyPlaces2
  apply congrArg (tab _)
  funext b
  rw [propext (good k _ kn (llt (look_le_self _ _) un)).1]

theorem sim_visible_exact {z i j x : M.obj} {n m d u w a : N M} (good : Good z i j x n m d)
    (un : u < n) (wn : w < n) (ah : a < lo w) :
    simVisible m u w a ↔ keyVisible (tripleWord2 z i j x w) (upperWord z i x u) (lo u) a := by
  unfold simVisible keyVisible
  apply exists_congr
  intro k
  refine and_congr_right fun kh => ?_
  rw [(upper_word_spec z i x u).2 _ kh,(triple_word2_spec z i j x w).2 _ ah,asN_v,asN_v]
  unfold triple2At key
  rw [IU311Internal.firstCode_exact]
  exact (good _ _ (llt (look_le_self _ _) un) (llt (ll (lo_le_self _) (look_le_self _ _)) wn)).1

theorem sim_trace_exact {z i j x : M.obj} {n m d u w : N M} (good : Good z i j x n m d) (un : u < n)
    (wn : w < n) : simTrace m u w = trace2 z i j x u w := by
  let T := tripleWord2 z i j x w
  let U := upperWord z i x u
  have h (b : N M) : b ≤ lo w → simPrefix m u w b = retained T U (lo u) b := by
    apply IU823FO.D.ind (r:=fun b => b ≤ lo w → simPrefix m u w b = retained T U (lo u) b) _ _ _ b
    · let b := Num.norm (V.root M)
      exact (b.le (Num.const (lo w))).imp ((sim_prefix_code (Num.const m) (Num.const u) (Num.const w) b).eq
        (retained_code (V.const T) (V.const U) (Num.const (lo u)) b))
    · intro _
      unfold simPrefix retained
      rw [iter_zero _ (fun a b => sim_step_code (Num.const m) (Num.const u) (Num.const w) a b),
        iter_zero _ (fun a b => retain_step_code (V.const T) (V.const U) (Num.const (lo u)) a b)]
    · intro b ih bh
      have ss : simPrefix m u w (S b) = simStep m u w b (simPrefix m u w b) :=
        iter_succ _ (fun a b => sim_step_code (Num.const m) (Num.const u) (Num.const w) a b) b
      rw [ss,retain_succ,ih (le_of_lt (Sle.mp bh))]
      unfold simStep retainStep
      rw [propext (sim_visible_exact good un wn (Sle.mp bh))]
  exact h _ (IU823FO.refl _)

theorem sim_triple_exact {z i j x : M.obj} {n m d u w : N M} (good : Good z i j x n m d)
    (un : u < n) (wn : w < n) :
    simTriple m d u w = restrTriple2 z i j x u w := by
  unfold simTriple restrTriple2
  rw [sim_places_exact good un (llt (lo_le_self _) wn),
    sim_word_exact good un (llt (ll (hi_le_self _) (hi_le_self _)) wn)]

theorem sim_triples_exact {z i j x : M.obj} {n m d u w : N M} (good : Good z i j x n m d)
    (un : u < n) (wn : w < n) :
    simTriples m d u w = restrTriples2 z i j x u w := by
  unfold simTriples restrTriples2
  dsimp only
  rw [sim_trace_exact good un wn]
  exact congrArg (tab _) (funext fun k => sim_triple_exact good un (llt (look_le_self _ _) wn))

def bound (a b : N M) := S (cp (middleWord a) b)

theorem sim_address_exact {z i j x : M.obj} {m d a b : N M}
    (good : Good z i j x (bound a b) m d) (r : N M) :
    simAddress m d r a b = edgeIndex2 z i j x r a b := by
  have u : middleWord a < bound a b := llt (cpL _ _) (next _)
  have t : b < bound a b := llt (cpR _ _) (next _)
  unfold simAddress edgeIndex2 restrictRecord2
  dsimp only
  rw [hi_cp,sim_word_exact good u (llt (ll (lo_le_self _) (hi_le_self _)) t),
    sim_triples_exact good u (llt (ll (hi_le_self _) (hi_le_self _)) t)]

end IU4101ThirdAddressArithmetic
