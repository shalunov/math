import KW922Eval

namespace InvariantsUniversality.Effective.KW922G17

open InvariantsUniversality.Effective.KW922Eval
open Nat (pair)

section Grow

abbrev Sub := ℕ → ℕ → ℕ

/- A stage replaces each old leaf by one operator with leaf children.
   The Bool selects union (true) or complement (false). -/
def changeLabel (u : Bool) (f : Sub) (d p i : ℕ) :=
  if 3 ≤ d then (if u then 2 else 1)
  else if d = 0 ∧ 3 ≤ p ∧ (u = true ∨ i = 0) then f (p-3) i + 3 else d

def grow (u : Bool) (f : Sub) (l : Y) (a : ℕ) :=
  changeLabel u f (l a) (l (a-1).unpair.2) (a-1).unpair.1

variable {l : Y} {a i : ℕ} {u : Bool} {f : Sub}

theorem grow_child (u : Bool) (f : Sub) (l : Y) (a i : ℕ) :
    grow u f l (child a i) = changeLabel u f (l (child a i)) (l a) i := by
  simp [grow, child]

theorem grow_used (u : Bool) (f : Sub) (h : l a ≠ 0) :
    grow u f l a = if 3 ≤ l a then (if u then 2 else 1) else l a := by
  simp [grow, changeLabel, h]

theorem old_absent (hs : Shape l) (h : 3 ≤ l a) (i : ℕ) :
    l (child a i) = 0 := by
  have e := hs.2 a i
  unfold Branch at e
  omega

theorem grow_leaf (hs : Shape l) (h : 3 ≤ l a) (hi : u = true ∨ i = 0) :
    grow u f l (child a i) = f (l a - 3) i + 3 := by
  simp [grow_child, changeLabel, old_absent hs h, h, hi]

end Grow

theorem grow_shape (u : Bool) (f : Sub) {l : Y} (hs : Shape l) : Shape (grow u f l) := by
  constructor
  · rw [grow_used u f hs.1]
    split_ifs <;> simp [hs.1]
  intro a i
  by_cases h : 3 ≤ l a
  · rw [grow_child, old_absent hs h i, grow_used u f (by omega : l a ≠ 0)]
    cases u <;> simp [changeLabel, Branch, h]
  have e := hs.2 a i
  rw [grow_child]
  simp only [Branch, grow, changeLabel, h, and_false, false_and, ↓reduceIte] at *
  split_ifs <;> omega

theorem grow_path (u : Bool) (f : Sub) {l : Y} (hs : Shape l) (hp : NoPath l) :
    NoPath (grow u f l) := by
  rintro ⟨g, hg⟩
  refine hp ⟨g, fun k => ?_⟩
  obtain ⟨i, hi, _⟩ := hg k
  obtain ⟨j, hj, hn⟩ := hg (k+1)
  refine ⟨i, hi, fun hz => ?_⟩
  rw [hj] at hn
  have h := (grow_shape u f hs).2 _ _ |>.mp hn
  simp [Branch, grow, changeLabel, hz] at h
  split at h <;> omega

section Semantics

def atom (y : Y) (d : ℕ) := y d.unpair.1 = d.unpair.2

/- Restrict the equations to used addresses so a graft can be read at its old root. -/
structure Reads (l : Y) (v : Bits) (P : ℕ → Prop) : Prop where
  neg : ∀ a, l a = 1 → (v a = true ↔ ¬ v (child a 0) = true)
  sup : ∀ a, l a = 2 → (v a = true ↔ ∃ i, v (child a i) = true)
  leaf : ∀ a d, l a = d + 3 → (v a = true ↔ P d)

variable {l : Y} {v : Bits} {P : ℕ → Prop} {y : Y}

theorem reads_of (h : Coherent l y v) : Reads l v (atom y) := by
  constructor
  · intro a e
    rw [h, e]
    simp [Rule]
  · intro a e
    rw [h, e]
    simp [Rule]
  · intro a d e
    rw [h, e]
    simp [Rule, atom]

def action (u : Bool) (f : Sub) (P : ℕ → Prop) (d : ℕ) :=
  if u then ∃ i, P (f d i) else ¬ P (f d 0)

theorem retreat {u : Bool} {f : Sub} (hs : Shape l) (h : Reads (grow u f l) v P) :
    Reads l v (action u f P) := by
  constructor
  · intro a e
    exact h.neg a (by rw [grow_used u f (by omega : l a ≠ 0), e]; rfl)
  · intro a e
    exact h.sup a (by rw [grow_used u f (by omega : l a ≠ 0), e]; rfl)
  · intro a d e
    have gr := grow_used u f (by omega : l a ≠ 0)
    rw [e, ite_eq_left (by omega)] at gr
    have leaf (i) (hi : u = true ∨ i = 0) : v (child a i) = true ↔ P (f d i) := by
      apply h.leaf
      rw [grow_leaf hs (by omega : 3 ≤ l a) hi, e, Nat.add_sub_cancel]
    cases u
    · exact (h.neg a gr).trans (not_congr (leaf 0 (.inr rfl)))
    · exact (h.sup a gr).trans (exists_congr fun i => leaf i (.inl rfl))

theorem reads_root {n : ℕ} (hn : Valid n) (hl : Labels n l) (hs : Shape l)
    (h : Reads l v (atom y)) : Holds n y ↔ v 0 = true := by
  let w : Bits := fun a => if l a = 0 then false else v a
  have hw : Coherent l y w := by
    intro a
    by_cases ha : l a = 0
    · simp [Rule, ha, w]
    have e (i) : Rule (l a) y (fun j => w (child a j)) i ↔
        Rule (l a) y (fun j => v (child a j)) i :=
      rule_ext fun j hj => ite_eq_right ((hs.2 a j).mpr hj)
    simp only [e, show w a = v a from ite_eq_right ha]
    match he : l a with
    | 0 => exact (ha he).elim
    | 1 => simpa [Rule] using h.neg a he
    | 2 => simpa [Rule] using h.sup a he
    | d + 3 => simpa [Rule, atom] using h.leaf a d he
  simpa [w, hs.1] using root_iff hn (y := y) (v := w) ⟨l, hl, hs, hw⟩

end Semantics

section Stage

open Encodable Denumerable Nat.Partrec

def specialize (e : Code) (n : ℕ) := encode (e.curry n)

theorem specialize_pr (e : Code) : Primrec (specialize e) :=
  Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const e) Primrec.id)

open Computable in
theorem compile_labels (k : ℕ → ℕ → ℕ → ℕ)
    (hk : Computable (fun x : ℕ × ℕ × ℕ => k x.1 x.2.1 x.2.2)) :
    ∃ e : Code, ∀ n l, Labels n l →
      Labels (specialize e n) (fun a => k (l a) (l (a-1).unpair.2) (a-1).unpair.1) := by
  let F (n a : ℕ) := ((ofNat Code n).eval a).bind fun d =>
    Part.map (fun p => k d p (a-1).unpair.1) ((ofNat Code n).eval (a-1).unpair.2)
  have u : Computable (fun x : ℕ × ℕ => (x.2-1).unpair) :=
    unpair.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).to_comp
  have hF : Partrec₂ F :=
    (Code.eval_part.comp ((Computable.ofNat Code).comp fst) snd).bind
      ((Code.eval_part.comp ((Computable.ofNat Code).comp (fst.comp fst))
        (snd.comp (u.comp fst))).map
          (hk.comp ((snd.comp fst).pair (snd.pair (fst.comp (u.comp (fst.comp fst)))))).to₂).to₂
  obtain ⟨e, he⟩ := Code.exists_code.mp (Partrec₂.unpaired'.mpr hF)
  refine ⟨e, ?_⟩
  intro n l hl
  have h := (labels_eval n l).mp hl
  apply (labels_eval _ _).mpr
  intro a
  rw [specialize, ofNat_encode, Code.eval_curry, he]
  simp only [Nat.unpaired, Nat.unpair_pair, F]
  exact Part.mem_bind (h a) (Part.mem_map _ (h (a-1).unpair.2))

open Primrec in
theorem change_pr (u : Bool) (f : Sub) (hf : Primrec₂ f) :
    Primrec fun x : ℕ × ℕ × ℕ => changeLabel u f x.1 x.2.1 x.2.2 := by
  have d : Primrec (fun x : ℕ × ℕ × ℕ => x.1) := fst
  have p : Primrec (fun x : ℕ × ℕ × ℕ => x.2.1) := fst.comp snd
  have i : Primrec (fun x : ℕ × ℕ × ℕ => x.2.2) := snd.comp snd
  exact Primrec.ite (nat_le.comp (const 3) d) (const (if u then 2 else 1))
    (Primrec.ite ((Primrec.eq.comp d (const 0)).and ((nat_le.comp (const 3) p).and
      ((Primrec.eq.comp (const u) (const true)).or (Primrec.eq.comp i (const 0)))))
      (nat_add.comp (hf.comp (nat_sub.comp p (const 3)) i) (const 3)) d)

/- Choice fixes a single program before specialization, independent of n. -/
noncomputable def stage (u : Bool) (f : Sub) (hf : Primrec₂ f) : ℕ → ℕ :=
  specialize (compile_labels (changeLabel u f) (change_pr u f hf).to_comp).choose

theorem stage_pr (u : Bool) (f : Sub) (hf : Primrec₂ f) : Primrec (stage u f hf) :=
  specialize_pr _

theorem stage_labels (u : Bool) (f : Sub) (hf : Primrec₂ f)
    {n : ℕ} {l : Y} (h : Labels n l) : Labels (stage u f hf n) (grow u f l) :=
  (compile_labels (changeLabel u f) (change_pr u f hf).to_comp).choose_spec n l h

end Stage

def graphInput (i s : ℕ) : Y := fun t => if t = 0 then i else s
def pack (y : Y) := probe (pair (y 0) (y 1))
def split (y : Y) := graphInput (y 0).unpair.1 (y 0).unpair.2

def keep : Sub := fun d _ => d

/- Branch zero tests the first component. All other branches repeat the second. -/
def component (d i : ℕ) :=
  if i = 0 then pair 0 d.unpair.2.unpair.1 else pair 1 d.unpair.2.unpair.2

def fibre (d i : ℕ) :=
  pair 0 (if d.unpair.1 = 0 then pair d.unpair.2 i else pair i d.unpair.2)

open Primrec in
theorem component_pr : Primrec₂ component := by
  have p := unpair.comp (snd.comp (unpair.comp (fst (β := ℕ))))
  exact (Primrec.ite (Primrec.eq.comp snd (const 0))
    (Primrec₂.natPair.comp (const 0) (fst.comp p))
    (Primrec₂.natPair.comp (const 1) (snd.comp p))).to₂

open Primrec in
theorem fibre_pr : Primrec₂ fibre := by
  have p := unpair.comp (fst (β := ℕ))
  exact (Primrec₂.natPair.comp (const 0)
    (Primrec.ite (Primrec.eq.comp (fst.comp p) (const 0))
      (Primrec₂.natPair.comp (snd.comp p) snd)
      (Primrec₂.natPair.comp snd (snd.comp p)))).to₂

theorem pack_atoms (y : Y) :
    action false keep (action true component (action false keep (atom y))) = atom (pack y) := by
  funext d
  apply propext
  simp [action, keep, atom, pack, probe]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp [component] at h0 h1
    rw [h0, h1, Nat.pair_unpair]
  · intro h i
    have e := congrArg Nat.unpair h
    rw [Nat.unpair_pair] at e
    simp [component, ← e]
    split <;> simp

theorem split_atoms (y : Y) : action true fibre (atom y) = atom (split y) := by
  funext d
  apply propext
  by_cases h : d.unpair.1 = 0
  · simp [action, atom, fibre, split, graphInput, h]
    constructor
    · rintro ⟨i, hi⟩
      rw [hi, Nat.unpair_pair]
    · intro e
      exact ⟨(y 0).unpair.2, by rw [← e, Nat.pair_unpair]⟩
  · simp [action, atom, fibre, split, graphInput, h]
    constructor
    · rintro ⟨i, hi⟩
      rw [hi, Nat.unpair_pair]
    · intro e
      exact ⟨(y 0).unpair.1, by rw [← e, Nat.pair_unpair]⟩

def TreeAt (n : ℕ) (l : Y) := Labels n l ∧ Shape l ∧ NoPath l

theorem TreeAt.next {n : ℕ} {l : Y} (h : TreeAt n l) (u : Bool) (f : Sub) (hf : Primrec₂ f) :
    TreeAt (stage u f hf n) (grow u f l) :=
  ⟨stage_labels u f hf h.1, grow_shape u f h.2.1, grow_path u f h.2.1 h.2.2⟩

theorem TreeAt.transfer {n m : ℕ} {l r : Y} (h : TreeAt n l) (g : TreeAt m r)
    (T : Y → Y) (back : ∀ y v, Reads r v (atom y) → Reads l v (atom (T y))) :
    Valid m ∧ ∀ y, Holds m y ↔ Holds n (T y) := by
  have hm : Valid m := ⟨r, g⟩
  refine ⟨hm, fun y => ?_⟩
  obtain ⟨v, hv⟩ := (hm.unique y).exists
  rw [root_iff hm hv]
  obtain ⟨s, hs, _, hc⟩ := hv
  rw [hs.unique g.1] at hc
  exact (reads_root (n := n) ⟨l, h⟩ h.1 h.2.1 (back y v (reads_of hc))).symm

theorem keep_pr : Primrec₂ keep := Primrec₂.left

noncomputable def packIndex (n : ℕ) :=
  stage false keep keep_pr (stage true component component_pr (stage false keep keep_pr n))

noncomputable def splitIndex := stage true fibre fibre_pr

theorem packIndex_pr : Primrec packIndex :=
  (stage_pr false keep keep_pr).comp
    ((stage_pr true component component_pr).comp (stage_pr false keep keep_pr))

theorem splitIndex_pr : Primrec splitIndex := stage_pr true fibre fibre_pr

theorem packIndex_computable : Computable packIndex := packIndex_pr.to_comp
theorem splitIndex_computable : Computable splitIndex := splitIndex_pr.to_comp

theorem packIndex_spec {n : ℕ} (hn : Valid n) :
    Valid (packIndex n) ∧ ∀ y, Holds (packIndex n) y ↔ Holds n (pack y) := by
  obtain ⟨l, h : TreeAt n l⟩ := hn
  have a := h.next false keep keep_pr
  have b := a.next true component component_pr
  refine h.transfer (b.next false keep keep_pr) pack (fun y v hv => ?_)
  rw [← pack_atoms]
  exact retreat h.2.1 (retreat a.2.1 (retreat b.2.1 hv))

theorem splitIndex_spec {n : ℕ} (hn : Valid n) :
    Valid (splitIndex n) ∧ ∀ y, Holds (splitIndex n) y ↔ Holds n (split y) := by
  obtain ⟨l, h : TreeAt n l⟩ := hn
  refine h.transfer (h.next true fibre fibre_pr) split (fun y v hv => ?_)
  rw [← split_atoms]
  exact retreat h.2.1 hv

theorem pack_graphInput (i s : ℕ) : pack (graphInput i s) = probe (pair i s) := rfl

theorem split_probe (i s : ℕ) : split (probe (pair i s)) = graphInput i s := by
  simp [split, probe, Nat.unpair_pair]

def tags (q : Q) (i : ℕ) := tag (q i.unpair.1 i.unpair.2)

def GraphCode (n : ℕ) (f : Y) :=
  Valid n ∧ ∀ i s, Holds n (graphInput i s) ↔ f i = s

theorem pack_decodes {n : ℕ} {q : Q} (h : Decodes n q) :
    GraphCode (packIndex n) (tags q) := by
  obtain ⟨hv, he⟩ := packIndex_spec h.1
  refine ⟨hv, fun i s => ?_⟩
  rw [he, pack_graphInput]
  simpa only [query, cell, Nat.pair_unpair, tags, eq_comm] using h.2 i.unpair.1 i.unpair.2 s

theorem split_decodes {n : ℕ} {q : Q} (h : GraphCode n (tags q)) :
    Decodes (splitIndex n) q := by
  obtain ⟨hv, he⟩ := splitIndex_spec h.1
  refine ⟨hv, fun r k s => ?_⟩
  rw [he, query, split_probe, h.2, tags, cell, Nat.unpair_pair]
  exact eq_comm

theorem decodes_iff (q : Q) : (∃ n, Decodes n q) ↔
    ∃ e : {n // Valid n}, ∀ i s, Holds e.val (graphInput i s) ↔ tags q i = s := by
  constructor
  · rintro ⟨n, hn⟩
    have h := pack_decodes hn
    exact ⟨⟨packIndex n, h.1⟩, h.2⟩
  · rintro ⟨⟨n, hn⟩, h⟩
    exact ⟨splitIndex n, split_decodes ⟨hn, h⟩⟩

end InvariantsUniversality.Effective.KW922G17
