import IU4101ThirdRecords

open IU16410 IU823FO IU4101ADRecoding IU4101ThirdAlphabet IU4101FirstSuccessorAlphabet
open IU4101FirstSuccessorRecords IU4101ThirdRecords IU4101ThirdProfile IU4101FirstSuccessorRestriction
open IU4101DualSuccessorPlacement IU4101DenseMixed Classical
noncomputable section
namespace IU4101ThirdRestriction
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def vec2 (z i D p : M.obj) (u : N M) :=
  tab (lo u) (fun j => rank2Digit p (symbolAt z i D (look u j)))

def restrictLetter2 (z i D p : M.obj) (u : N M) := cp (tag p) (vec2 z i D p u)

theorem restrict_letter2_code {z i D p : Γ → M.obj} {u : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (dp : V A p) (du : Num A u) :
    Num A (fun t => restrictLetter2 (z t) (i t) (D t) (p t) (u t)) :=
  (Num.norm (IU311Internal.vFirstCodeAll dp)).cp
    (du.lo.tab (show FnV A (fun t j => rank2Digit (p t) (symbolAt (z t) (i t) (D t) (look (u t) j))) from
      rank2_digit_code dp.up (symbol_at_code dz.up di.up dd.up (du.up.look (Num.norm (V.last A))))))

theorem vec2_read (z i D p : M.obj) {u j : N M} (h : j < lo u) :
    look (vec2 z i D p u) j = rank2Digit p (symbolAt z i D (look u j)) :=
  look_tab (a:=fun k => rank2Digit p (symbolAt z i D (look u k))) (graph_exists (rank2_digit_code (V.const p)
    (symbol_at_code (V.const z) (V.const i) (V.const D)
      ((Num.const u).look (Num.norm (V.root M)))))) h

def restrictWord2 (z i j D : M.obj) (u v : N M) :=
  tab (lo v) (fun k => restrictLetter2 z i D (symbol2At z i j D (look v k)) u)

theorem restrict_word2_code {z i j D : Γ → M.obj} {u v : Γ → N M}
    (dz : V A z) (di : V A i) (dj : V A j) (dd : V A D) (du : Num A u) (dv : Num A v) :
    Num A (fun t => restrictWord2 (z t) (i t) (j t) (D t) (u t) (v t)) :=
  dv.lo.tab (show FnV A (fun t k =>
    restrictLetter2 (z t) (i t) (D t) (symbol2At (z t) (i t) (j t) (D t) (look (v t) k)) (u t)) from
      restrict_letter2_code dz.up di.up dd.up
        (symbol2_at_code dz.up di.up dj.up dd.up (dv.up.look (Num.norm (V.last A)))) du.up)

theorem restrict_word2_read (z i j D : M.obj) (u v : N M) {k : N M} (h : k < lo v) :
    look (restrictWord2 z i j D u v) k = restrictLetter2 z i D (symbol2At z i j D (look v k)) u :=
  look_tab (a:=fun k => restrictLetter2 z i D (symbol2At z i j D (look v k)) u)
    (graph_exists (restrict_letter2_code (V.const z) (V.const i) (V.const D)
    (symbol2_at_code (V.const z) (V.const i) (V.const j) (V.const D)
      ((Num.const v).look (Num.norm (V.root M)))) (Num.const u))) h

def keyPlaces2 (z i D : M.obj) (u k : N M) :=
  tab (lo u) (fun j => if symbolAt z i D k = symbolAt z i D (look u j) then 1 else 0)

theorem key_places2_code {z i D : Γ → M.obj} {u k : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (du : Num A u) (dk : Num A k) :
    Num A (fun t => keyPlaces2 (z t) (i t) (D t) (u t) (k t)) :=
  du.lo.tab (show FnV A (fun t j =>
    if symbolAt (z t) (i t) (D t) (k t) = symbolAt (z t) (i t) (D t) (look (u t) j) then 1 else 0)
    from Num.cond ((symbol_at_code dz.up di.up dd.up dk.up).eq
      (symbol_at_code dz.up di.up dd.up (du.up.look (Num.norm (V.last A))))) (Num.const 1) (Num.const 0))

theorem places2_read (z i D : M.obj) (u k : N M) {j : N M} (h : j < lo u) :
    look (keyPlaces2 z i D u k) j = 1 ↔ symbolAt z i D k = symbolAt z i D (look u j) := by
  have r : Inside (fun j => if symbolAt z i D k = symbolAt z i D (look u j) then (1 : N M) else 0) :=
    graph_exists (Num.cond ((V.const (symbolAt z i D k)).eq
      (symbol_at_code (V.const z) (V.const i) (V.const D)
        ((Num.const u).look (Num.norm (V.root M))))) (Num.const 1) (Num.const 0))
  unfold keyPlaces2
  rw [look_tab r h]
  by_cases p : symbolAt z i D k = symbolAt z i D (look u j) <;> simp [p,(nz (M:=M)).symm]

def restrTriple2 (z i j D : M.obj) (u k : N M) :=
  cp (keyPlaces2 z i D u (lo k))
    (cp (lo (hi k)) (restrictWord2 z i j D u (hi (hi k))))

theorem restr_triple2_code {z i j D : Γ → M.obj} {u k : Γ → N M}
    (dz : V A z) (di : V A i) (dj : V A j) (dd : V A D) (du : Num A u) (dk : Num A k) :
    Num A (fun t => restrTriple2 (z t) (i t) (j t) (D t) (u t) (k t)) :=
  (key_places2_code dz di dd du dk.lo).cp
    (dk.hi.lo.cp (restrict_word2_code dz di dj dd du dk.hi.hi))

def trace2 (z i j D : M.obj) (u w : N M) :=
  retained (tripleWord2 z i j D w) (upperWord z i D u) (lo u) (lo w)

theorem trace2_code {z i j D : Γ → M.obj} {u w : Γ → N M}
    (dz : V A z) (di : V A i) (dj : V A j) (dd : V A D) (du : Num A u) (dw : Num A w) :
    Num A (fun t => trace2 (z t) (i t) (j t) (D t) (u t) (w t)) :=
  retained_code (triple_word2_code dz di dj dd dw) (upper_word_code dz di dd du) du.lo dw.lo

def restrTriples2 (z i j D : M.obj) (u w : N M) :=
  let t := trace2 z i j D u w
  tab (lo t) (fun k => restrTriple2 z i j D u (look w (lo (look t k))))

theorem restr_triples2_code {z i j D : Γ → M.obj} {u w : Γ → N M}
    (dz : V A z) (di : V A i) (dj : V A j) (dd : V A D) (du : Num A u) (dw : Num A w) :
    Num A (fun t => restrTriples2 (z t) (i t) (j t) (D t) (u t) (w t)) :=
  let t := trace2_code dz di dj dd du dw
  t.lo.tab (show FnV A (fun a k => restrTriple2 (z a) (i a) (j a) (D a) (u a)
    (look (w a) (lo (look (trace2 (z a) (i a) (j a) (D a) (u a) (w a)) k)))) from
    restr_triple2_code dz.up di.up dj.up dd.up du.up
      (dw.up.look ((t.up.look (Num.norm (V.last A))).lo)))

/-- Genuine printed restriction of a rank-two record to a finite word
    of preceding tagged names: keeps exact stamp and key positions in
    original order, discards the invisible triples, and observes each
    selected high letter by its genuine tag/finite profile. -/
def restrictRecord2 (z i j D : M.obj) (u r : N M) :=
  cp (lo r) (cp (restrictWord2 z i j D u (lo (hi r))) (restrTriples2 z i j D u (hi (hi r))))

theorem restrict_record2_code {z i j D : Γ → M.obj} {u r : Γ → N M}
    (dz : V A z) (di : V A i) (dj : V A j) (dd : V A D) (du : Num A u) (dr : Num A r) :
    Num A (fun t => restrictRecord2 (z t) (i t) (j t) (D t) (u t) (r t)) :=
  dr.lo.cp ((restrict_word2_code dz di dj dd du dr.hi.lo).cp
    (restr_triples2_code dz di dj dd du dr.hi.hi))

theorem trace2_exact (z i j D : M.obj) (u w a k : N M) :
    IU4101SingleMatching.Meets (trace2 z i j D u w) a k ↔ a < lo w ∧
      (∃ s : N M, s < lo u ∧ symbolAt z i D (look u s) = symbolAt z i D (lo (look w a))) ∧ k = 0 := by
  unfold trace2
  rw [retained_exact]
  refine and_congr_right fun h => and_congr_left' ?_
  unfold keyVisible
  apply exists_congr
  intro s
  apply and_congr_right
  intro sh
  have he := (triple_word2_spec z i j D w).2 a.v h
  have hu := (upper_word_spec z i D u).2 s.v sh
  rw [he,hu,asN_v,asN_v]
  unfold triple2At key
  rw [IU311Internal.firstCode_exact]

theorem trace2_order (z i j D : M.obj) (u w : N M) {a b : N M}
    (ab : a < b) (bl : b < lo (trace2 z i j D u w)) :
    lo (look (trace2 z i j D u w) a) < lo (look (trace2 z i j D u w) b) :=
  retained_in_order _ _ _ _ _ _ ab bl

end IU4101ThirdRestriction
