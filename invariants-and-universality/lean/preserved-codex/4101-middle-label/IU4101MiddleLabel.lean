import IU4101TwoSortStage
import IU4101ThirdRecords

open IU16410 IU823FO IU4101ADRecoding IU4101TwoSortStage IU4101FirstSuccessorAlphabet
open IU4101FirstSuccessorRecords IU4101ThirdRecords Classical
noncomputable section
namespace IU4101OrderedNumericWords
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def appendPrefix (u v : N M) := iter u (fun i t => snoc t (look v i))

def append (u v : N M) := appendPrefix u v (lo v)

theorem append_prefix_code {u v n : Γ → N M} (du : Num A u) (dv : Num A v) (dn : Num A n) :
    Num A (fun x => appendPrefix (u x) (v x) (n x)) :=
  Num.iter (s:=fun x i t => snoc t (look (v x) i)) du dn
    (snoc_code (Num.norm (V.last A.up)) (dv.up.up.look (Num.norm (V.last A)).up))

theorem append_code {u v : Γ → N M} (du : Num A u) (dv : Num A v) :
    Num A (fun x => append (u x) (v x)) := append_prefix_code du dv dv.lo

theorem append_prefix_zero (u v : N M) : appendPrefix u v 0 = u :=
  iter_zero u (fun d t => snoc_code t ((Num.const v).look d))

theorem append_prefix_succ (u v n : N M) : appendPrefix u v (S n) =
    snoc (appendPrefix u v n) (look v n) := by
  have step : Step (fun i t => snoc t (look v i)) := fun d t => snoc_code t ((Num.const v).look d)
  exact iter_succ u step n

theorem plus_zero_right (a : N M) : plus a 0 = a := iter_zero a (fun _ b => b.s)

theorem plus_succ_right (a b : N M) : plus a (S b) = S (plus a b) :=
  iter_succ a (fun _ t => t.s) b

theorem plus_strict_right (a : N M) {b c : N M} (h : b < c) : plus a b < plus a c := by
  apply IU823FO.D.ind (r:=fun c => ∀ b : N M, b < c → plus a b < plus a c) _ _ _ c b h
  · apply IU823FO.D.allN
    let c := (Num.norm (V.root M)).up
    let b := Num.norm (V.last (base M))
    exact (b.lt c).imp (((Num.const a).add b).lt ((Num.const a).add c))
  · intro b h
    exact (lt0 _ h).elim
  · intro c h b bh
    rw [plus_succ_right]
    rcases ltS.mp bh with rfl|l
    · exact next _
    · exact IU823FO.trans (h b l) (next _)

theorem append_prefix_length (u v n : N M) : lo (appendPrefix u v n) = plus (lo u) n := by
  apply IU823FO.D.ind (r:=fun n => lo (appendPrefix u v n) = plus (lo u) n) _ _ _ n
  · let d := Num.norm (V.root M)
    exact (append_prefix_code (Num.const u) (Num.const v) d).lo.eq ((Num.const (lo u)).add d)
  · rw [append_prefix_zero,plus_zero_right]
  · intro n ih
    rw [append_prefix_succ,snoc_len,ih,plus_succ_right]

theorem append_prefix_left (u v n : N M) : Initial u (appendPrefix u v n) := by
  apply IU823FO.D.ind (r:=fun n => Initial u (appendPrefix u v n)) _ _ _ n
  · exact initial_code (Num.const u)
      (append_prefix_code (Num.const u) (Num.const v) (Num.norm (V.root M)))
  · rw [append_prefix_zero]
    exact initial_refl _
  · intro n ih
    rw [append_prefix_succ]
    exact initial_trans ih (initial_snoc _ _)

theorem append_prefix_read_right (u v n : N M) : ∀ k : N M, k < n →
    look (appendPrefix u v n) (plus (lo u) k) = look v k := by
  apply IU823FO.D.ind (r:=fun n => ∀ k : N M, k < n →
    look (appendPrefix u v n) (plus (lo u) k) = look v k) _ _ _ n
  · apply IU823FO.D.allN
    let k := Num.norm (V.last (base M))
    let n := (Num.norm (V.root M)).up
    exact (k.lt n).imp (((append_prefix_code (Num.const u) (Num.const v) n).look
      ((Num.const (lo u)).add k)).eq ((Num.const v).look k))
  · intro k h
    exact (lt0 _ h).elim
  · intro n ih k hn
    rw [append_prefix_succ]
    rcases ltS.mp hn with rfl|l
    · rw [←append_prefix_length u v k,snoc_read_last]
    · have kh := plus_strict_right (lo u) l
      rw [←append_prefix_length u v n] at kh
      rw [snoc_read_old _ _ kh,ih _ l]

theorem append_length (u v : N M) : lo (append u v) = plus (lo u) (lo v) :=
  append_prefix_length _ _ _

theorem append_left (u v : N M) : Initial u (append u v) := append_prefix_left _ _ _

theorem append_read_right (u v : N M) {k : N M} (h : k < lo v) :
    look (append u v) (plus (lo u) k) = look v k := append_prefix_read_right _ _ _ _ h

/-- Exact extraction of the two original words from their ordered
    concatenations under the actual sorted semantic readout. -/
theorem append_semantic_injective (f : N M → M.obj) (u v a b : N M)
    (lu : lo u = lo a) (lv : lo v = lo b)
    (h : ∀ j : N M, j < lo (append u v) →
      f (look (append u v) j) = f (look (append a b) j)) :
    (∀ k : N M, k < lo u → f (look u k) = f (look a k)) ∧
      ∀ k : N M, k < lo v → f (look v k) = f (look b k) := by
  refine ⟨fun k kh => ?_,fun k kh => ?_⟩
  · have e := h k (tll kh (append_left u v).1)
    rw [(append_left u v).2 _ kh,(append_left a b).2 _ (lu ▸ kh)] at e
    exact e
  · have k' : plus (lo u) k < lo (append u v) :=
      (append_length u v).symm ▸ plus_strict_right (lo u) kh
    have e := h _ k'
    rw [append_read_right u v kh,lu,append_read_right a b (lv ▸ kh)] at e
    exact e

end IU4101OrderedNumericWords


open IU16410 IU823FO IU4101ADRecoding IU4101TwoSortStage IU4101FirstSuccessorAlphabet
open IU4101FirstSuccessorRecords IU4101ThirdRecords IU4101OrderedNumericWords Classical
namespace IU4101MiddleLabel
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 5000000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def main (r : N M) := lo (hi r)
def rest (r : N M) := hi (hi r)
def triple (r k : N M) := look (rest r) k
def stamp (t : N M) := lo (hi t)
def wordOf (t : N M) := hi (hi t)
def markerIndex (t : N M) := S (cp 0 (lo t))
def oneMarker (t : N M) := snoc 0 (markerIndex t)
def chunk (t : N M) := append (oneMarker t) (wordOf t)

def front (r : N M) := iter (main r) (fun k u => append u (chunk (triple r k)))
def middleWord (r : N M) := front r (lo (rest r))

def stamps (r : N M) := tab (lo (rest r)) (fun k => cp (stamp (triple r k)) (lo (wordOf (triple r k))))
def label (r : N M) := cp (lo r) (cp (lo (main r)) (stamps r))

private theorem marker_code {t : Γ → N M} (dt : Num A t) :
    Num A (fun x => oneMarker (t x)) :=
  snoc_code (Num.const 0) ((Num.const 0).cp dt.lo).s

private theorem chunk_code {t : Γ → N M} (dt : Num A t) :
    Num A (fun x => chunk (t x)) := append_code (marker_code dt) dt.hi.hi

theorem front_code {r k : Γ → N M} (dr : Num A r) (dk : Num A k) :
    Num A (fun x => front (r x) (k x)) :=
  Num.iter (s:=fun x k u => append u (chunk (triple (r x) k))) dr.hi.lo dk
    (append_code (Num.norm (V.last A.up)) (chunk_code
      (dr.up.up.hi.hi.look (Num.norm (V.last A)).up)))

theorem middle_word_code {r : Γ → N M} (dr : Num A r) :
    Num A (fun x => middleWord (r x)) := front_code dr dr.hi.hi.lo

theorem stamps_code {r : Γ → N M} (dr : Num A r) : Num A (fun x => stamps (r x)) := by
  let t := dr.up.hi.hi.look (Num.norm (V.last A))
  exact dr.hi.hi.lo.tab (t.hi.lo.cp t.hi.hi.lo)

theorem label_code {r : Γ → N M} (dr : Num A r) : Num A (fun x => label (r x)) :=
  dr.lo.cp (dr.hi.lo.lo.cp (stamps_code dr))

theorem front_zero (r : N M) : front r 0 = main r :=
  iter_zero _ (fun dk du => append_code du (chunk_code ((Num.const (rest r)).look dk)))

theorem front_succ (r k : N M) :
    front r (S k) = append (front r k) (chunk (triple r k)) := by
  have step : Step (fun k u => append u (chunk (triple r k))) := fun dk du =>
    append_code du (chunk_code ((Num.const (rest r)).look dk))
  exact iter_succ _ step k

theorem front_mono (r : N M) {k n : N M} (h : k ≤ n) :
    Initial (front r k) (front r n) := by
  apply IU823FO.D.ind (r:=fun n => ∀ k, k ≤ n → Initial (front r k) (front r n)) _ _ _ n k h
  · apply IU823FO.D.allN
    let k := Num.norm (V.last (base M))
    let n := (Num.norm (V.root M)).up
    exact (k.le n).imp (initial_code (front_code (Num.const r) k) (front_code (Num.const r) n))
  · intro k h
    rcases h with rfl|h
    · exact initial_refl _
    · exact (lt0 _ h).elim
  · intro n ih k h
    rcases h with rfl|h
    · exact initial_refl _
    · rw [front_succ]
      exact initial_trans (ih _ (ltS.mp h)) (append_left _ _)

theorem marker_length (t : N M) : lo (oneMarker t) = 1 := by
  rw [oneMarker,snoc_len,lo_zero]
  rfl

theorem marker_read (t : N M) : look (oneMarker t) 0 = markerIndex t := by
  unfold oneMarker
  have q := snoc_read_last (0 : N M) (markerIndex t)
  rwa [lo_zero] at q

theorem stamps_read (r : N M) {k : N M} (h : k < lo (rest r)) :
    look (stamps r) k = cp (stamp (triple r k)) (lo (wordOf (triple r k))) := by
  let t := (Num.const (rest r)).look (Num.norm (V.root M))
  exact look_tab (a:=fun k => cp (stamp (triple r k)) (lo (wordOf (triple r k))))
    (graph_exists (t.hi.lo.cp t.hi.hi.lo)) h

theorem label_readback {r s : N M} (h : label r = label s) :
    lo r = lo s ∧ lo (main r) = lo (main s) ∧ lo (rest r) = lo (rest s) ∧
    ∀ k : N M, k < lo (rest r) → stamp (triple r k) = stamp (triple s k) ∧
      lo (wordOf (triple r k)) = lo (wordOf (triple s k)) := by
  obtain ⟨head,e⟩ := cp_inj h
  obtain ⟨len,e⟩ := cp_inj e
  have l : lo (rest r) = lo (rest s) := by
    have q := congrArg lo e
    simpa only [stamps,lo_tab] using q
  refine ⟨head,len,l,fun k kh => ?_⟩
  have q := congrArg (fun t => look t k) e
  rw [stamps_read r kh,stamps_read s (l ▸ kh)] at q
  exact cp_inj q

theorem front_lengths {r s : N M} (h : label r = label s) (n : N M) :
    n ≤ lo (rest r) → lo (front r n) = lo (front s n) := by
  have data := label_readback h
  apply IU823FO.D.ind (r:=fun n => n ≤ lo (rest r) → lo (front r n) = lo (front s n)) _ _ _ n
  · let n := Num.norm (V.root M)
    exact (n.le (Num.const (lo (rest r)))).imp
      ((front_code (Num.const r) n).lo.eq (front_code (Num.const s) n).lo)
  · intro _
    rw [front_zero,front_zero,data.2.1]
  · intro k hk le
    have l := Sle.mp le
    have w := (data.2.2.2 k l).2
    rw [front_succ,front_succ,append_length,append_length,hk (le_of_lt l),
      chunk,chunk,append_length,append_length,marker_length,marker_length,w]

theorem semantic_front {r s : N M} (h : label r = label s)
    (f : N M → M.obj)
    (same : ∀ k : N M, k < lo (middleWord r) →
      f (look (middleWord r) k) = f (look (middleWord s) k))
    {n : N M} (nh : n ≤ lo (rest r)) :
    ∀ k : N M, k < lo (front r n) → f (look (front r n) k) = f (look (front s n) k) := by
  intro k kh
  have data := label_readback h
  have a := front_mono r nh
  have b := front_mono s (data.2.2.1 ▸ nh)
  have hi : k < lo (front s n) := front_lengths h n nh ▸ kh
  have q := same k (tll kh a.1)
  rw [show middleWord r = front r (lo (rest r)) from rfl,
    show middleWord s = front s (lo (rest s)) from rfl,a.2 _ kh,b.2 _ hi] at q
  exact q

theorem semantic_chunks {r s : N M} (h : label r = label s)
    (f : N M → M.obj)
    (same : ∀ k : N M, k < lo (middleWord r) →
      f (look (middleWord r) k) = f (look (middleWord s) k))
    {n : N M} (nh : n < lo (rest r)) :
    f (markerIndex (triple r n)) = f (markerIndex (triple s n)) ∧
    ∀ k : N M, k < lo (wordOf (triple r n)) →
      f (look (wordOf (triple r n)) k) = f (look (wordOf (triple s n)) k) := by
  have data := label_readback h
  have w := (data.2.2.2 n nh).2
  have hi := front_lengths h n (le_of_lt nh)
  have words := semantic_front h f same (Sle.mpr nh)
  rw [front_succ,front_succ] at words
  have l : lo (chunk (triple r n)) = lo (chunk (triple s n)) := by
    rw [chunk,chunk,append_length,append_length,marker_length,marker_length,w]
  have p := (append_semantic_injective f _ _ _ _ hi l words).2
  have h' := append_semantic_injective f _ _ _ _ ((marker_length _).trans (marker_length _).symm) w p
  have m := h'.1 0 (by rw [marker_length]; exact next 0)
  rw [marker_read,marker_read] at m
  exact ⟨m,h'.2⟩

private theorem upper_word_of_eq (z i D : M.obj) {a b : N M} (l : lo a = lo b)
    (h : ∀ k : N M, k < lo a → symbolAt z i D (look a k) = symbolAt z i D (look b k)) :
    upperWord z i D a = upperWord z i D b := by
  apply IU311Internal.On.ext (l ▸ (upper_word_spec z i D a).1.1) (upper_word_spec z i D b).1.1
  intro n ln
  let k : N M := ⟨n,IU311Internal.bounded_nat (lo b) n ln⟩
  have ka : k < lo a := l.symm ▸ ln
  rw [(upper_word_spec z i D a).2 n ka,(upper_word_spec z i D b).2 n ln,show asN M n = k from asN_v k]
  exact h k ka

/-- For each genuine rank-one record the printed numerical label and
    flattened word (main word, each tagged key marker, each payload word)
    recover exactly that semantic record, even in nonstandard lengths. -/
theorem label_word_identifies (z i D : M.obj) {r s : N M}
    (h : label r = label s)
    (same : ∀ k : N M, k < lo (middleWord r) →
      symbolAt z i D (look (middleWord r) k) = symbolAt z i D (look (middleWord s) k)) :
    packedRecord z i D r = packedRecord z i D s := by
  have data := label_readback h
  have main0 := semantic_front h (symbolAt z i D) same (zle (lo (rest r)))
  rw [front_zero,front_zero] at main0
  have ma := upper_word_of_eq z i D data.2.1 main0
  have t : tripleWord z i D (rest r) = tripleWord z i D (rest s) := by
    apply IU311Internal.On.ext (data.2.2.1 ▸ (triple_word_spec z i D (rest r)).1.1)
      (triple_word_spec z i D (rest s)).1.1
    intro k ks
    let n : N M := ⟨k,IU311Internal.bounded_nat (lo (rest s)) k ks⟩
    have nr : n < lo (rest r) := data.2.2.1.symm ▸ ks
    have e := semantic_chunks h (symbolAt z i D) same nr
    have sw := data.2.2.2 n nr
    have uh := upper_word_of_eq z i D sw.2 e.2
    have marker {v : N M} : symbolAt z i D (markerIndex v) = markerSymbol (IU4101BottomRecords.nameAt z D (lo v)).v := by
      simp [symbolAt,markerIndex,sn,pred_s]
    have m := e.1
    rw [marker,marker] at m
    have key := (op_inj m).2
    rw [(triple_word_spec z i D (rest r)).2 k nr,(triple_word_spec z i D (rest s)).2 k ks,
      show asN M k = n from asN_v n]
    change tripleAt z i D (triple r n) = tripleAt z i D (triple s n)
    unfold tripleAt
    simp only [stamp,wordOf] at sw uh
    rw [key,sw.1,uh]
  change M.ordered (lo r).v (M.ordered (upperWord z i D (main r)) (tripleWord z i D (rest r))) =
    M.ordered (lo s).v (M.ordered (upperWord z i D (main s)) (tripleWord z i D (rest s)))
  rw [data.1,ma,t]

end IU4101MiddleLabel
