import IU491History

/-! The category regularization and finite extensions in the column lemma. -/
namespace InvariantsUniversality.JPCube.Effective
open Set JP491EffectiveSeparation Computable

theorem assignment_fn {a : RealVar → Cantor} {b : RealVar → ℕ → ℕ}
    (ha : Fn a) (hb : Fn b) :
    Fn (fun r => assignment (a r) (range (b r))) := by
  classical
  have h : Ar (fun r i => i ∈ range (b r)) := by
    change Ar (fun r i => ∃ j, b r j = i)
    apply Ar.ex
    exact hb.graph.sub (snd.pair fst)
  have g : Ar (fun r (z : ℕ × Option Bool) => some (a r z.1) = z.2) :=
    (ha.map option_some).graph
  exact (((h.sub fst).conj (Ar.eq (const none) snd)).disj ((h.neg.sub fst).conj g)).equiv
    fun r z => by by_cases e : z.1 ∈ range (b r) <;> simp [assignment, e]

theorem columns_onto {J : Type*} {col : ℕ → J} (hc : ColumnInfinite col) :
    Function.Surjective col := by
  intro j
  obtain ⟨b, _, hb⟩ := exists_bit_ge hc j 0
  exact ⟨b, hb⟩

namespace Category
def update (c : Code) (T : Table Unit) (a : Addr) (_ : Unit) : Space :=
  if c a = none then ⋃ i : ℕ, T (a ++ [i]) ()
  else if c a = some none then interior (T (a ++ [0]) ())ᶜ
  else cyl (payload (c a))

theorem local_update (c : Code) : Local c (update c) := by
  intro a T U eq
  funext i
  unfold update
  split
  · next h => exact iUnion_congr fun n => congrFun (eq _ ⟨n,rfl,.inl h⟩) ()
  · split
    · next h => rw [eq _ ⟨0,rfl,.inr ⟨h,rfl⟩⟩]
    · rfl

theorem update_ar {c : Code} (hc : Computable c) :
    AO (fun r (z : Addr × Unit) => update c (table Unit r) z.1 z.2) := by
  unfold update
  apply AO.ite (Ar.eq (hc.comp fst) (const none))
  · apply AO.sup
    exact lookupOpen (list_concat.comp (fst.comp fst) snd) (const ())
  apply AO.ite (Ar.eq (hc.comp fst) (const (some none)))
  · exact (lookupOpen (list_concat.comp fst (const 0)) (const ())).exterior
  exact AO.cyl (pay_comp.comp (hc.comp fst))

def clean (U : Space) : Space := U ∪ interior Uᶜ

theorem clean_dense (U : Space) : Dense (clean U) := by
  rw [dense_iff_inter_open]
  intro V hV hne
  by_cases e : (V ∩ U).Nonempty
  · obtain ⟨x,hx,hy⟩ := e
    exact ⟨x, hx, Or.inl hy⟩
  · obtain ⟨x,hx⟩ := hne
    have sub : V ⊆ Uᶜ := fun y hy hu => e ⟨y,hy,hu⟩
    exact ⟨x,hx,Or.inr (interior_maximal sub hV hx)⟩

theorem correct {c : Code} (h : WellFounded (Child c)) {T : Table Unit}
    (e : T = update c T) {x : Cantor} (hx : ∀ a, x ∈ clean (T a ())) (a : Addr) :
    x ∈ denote c h a ↔ x ∈ T a () := by
  induction a using h.induction with
  | h a ih =>
    have eq := congrFun (congrFun e a) ()
    cases he : c a with
    | none =>
      rw [denote_union _ _ _ he, eq]
      simp only [update, he, ↓reduceIte, mem_iUnion]
      exact exists_congr fun i => ih _ ⟨i,rfl,.inl he⟩
    | some l =>
      cases l with
      | none =>
        rw [denote_compl _ _ _ he, eq, Set.mem_compl_iff, ih _ ⟨0,rfl,.inr ⟨he,rfl⟩⟩]
        simp only [update, he, reduceCtorEq, ↓reduceIte]
        exact ⟨fun hn => (hx _).resolve_left hn, fun hi => interior_subset hi⟩
      | some u =>
        rw [denote_cylinder _ _ _ _ he, eq]
        simp [update, he, payload, cyl]

def addr (n : ℕ) : Addr := (Encodable.decode n).getD []

theorem addr_onto : Function.Surjective addr :=
  fun a => ⟨Encodable.encode a, by simp [addr]⟩

def demand (r : RealVar) (n : ℕ) : Space := clean (table Unit r (addr n) ())

theorem demands : AO demand := by
  have h : Computable addr := Computable.decode.option_getD (const [])
  have g := lookupOpen h (const ())
  exact g.union g.exterior

theorem start {c : Code} (h : WellFounded (Child c)) (r : RealVar)
    (e : table Unit r = update c (table Unit r))
    (hn : ¬IsMeagre (denote c h [])) : ∃ u, cyl u ⊆ table Unit r [] () := by
  have err : IsMeagre (⋃ n, (demand r n)ᶜ) :=
    isMeagre_iUnion fun n => (isClosed_compl_and_isNowhereDense_compl.mpr
      ⟨demands.op r n, clean_dense _⟩).2.isMeagre
  by_contra bad
  apply hn
  apply err.mono
  intro x hx
  by_contra he
  have good (a : Addr) : x ∈ clean (table Unit r a ()) := by
    obtain ⟨n, rfl⟩ := addr_onto a
    exact Set.notMem_compl_iff.mp fun h' => he (mem_iUnion.mpr ⟨n,h'⟩)
  have ht := (correct h e good []).mp hx
  obtain ⟨k, _, hk⟩ := exists_prefix (gen_open _) ht 0
  exact bad ⟨word x k, by rwa [cylWord]⟩

abbrev Pfx := W × List ℕ
abbrev Move := ℕ × W

def node (p : Pfx) : Node := ⟨pad p.1, p.1.length, p.2.toFinset⟩
def post (p : Pfx) (m : Move) : Pfx := (m.2, m.1 :: p.2)

def agrees (p : Pfx) (v : W) : Prop :=
  ∀ i, i < p.1.length → i ∉ p.2 → pad v i = pad p.1 i

theorem agrees_iff (p : Pfx) (v : W) : agrees p v ↔ pad v ∈ (node p).box := by
  simp [agrees, node, Node.box]

def inside (p : Pfx) (U : Space) : Prop :=
  ∀ v : W, v.length = p.1.length → agrees p v → cyl v ⊆ U

theorem inside_iff (p : Pfx) (U : Space) : inside p U ↔ (node p).box ⊆ U := by
  constructor
  · intro h x hx
    have he (i : ℕ) (hi : i < p.1.length) : pad (word x p.1.length) i = x i := by
      simp [pad, word, hi]
    exact h (word x p.1.length) (by simp [word])
      (fun i hi hn => (he i hi).trans (hx i hi (by simpa [node]))) (memWord _ _)
  · intro h v hv he x hx
    apply h
    intro i hi hn
    exact (PiNat.mem_cylinder_iff.mp hx i (hv.symm ▸ hi)).trans ((agrees_iff p v).mp he i hi hn)

variable {J : Type*} {col : ℕ → J}

def ok (col : ℕ → J) (r : RealVar) (n : ℕ) (p : Pfx) (m : Move) : Prop :=
  p.1.length ≤ m.1 ∧ col m.1 = col n.unpair.1 ∧ m.1 < m.2.length ∧
  agrees p m.2 ∧ inside (post p m) (demand r n)

theorem possible (hc : ColumnInfinite col) (r : RealVar) (n : ℕ) (p : Pfx) :
    ∃ m, ok col r n p m := by
  obtain ⟨b,hb,hcol⟩ := exists_bit_ge hc (col n.unpair.1) p.1.length
  obtain ⟨q,he,hstop,hfree,hsub⟩ :=
    (node p).step (b := b) hb (demands.op r n) (clean_dense _)
  let v := word q.base q.stop
  have len : v.length = q.stop := by simp [v,word]
  have eq (i : ℕ) (hi : i < q.stop) : pad v i = q.base i := by simp [pad,v,word,hi]
  refine ⟨(b,v), hb, hcol, (show b < v.length by rwa [len]), ?_, ?_⟩
  · intro i hi hn
    exact (eq i (lt_of_lt_of_le hi he.1)).trans (he.2.2 i hi (by simpa [node])).2
  · apply (inside_iff _ _).mpr
    intro x hx
    apply hsub
    intro i hi hn
    rw [← eq i hi]
    exact hx i (show i < v.length by rwa [len]) (by simpa [node,post,hfree] using hn)

theorem pad_comp : Computable₂ pad :=
  ((list_getElem?.comp fst snd).option_getD (const false)).to₂

theorem agrees_ar {α : Type} [Primcodable α] {p : α → Pfx} {v : α → W}
    (hp : Computable p) (hv : Computable v) :
    Ar (fun _ z => agrees (p z) (v z)) := by
  unfold agrees
  apply Ar.all
  have g := hp.comp (Computable.fst (β := ℕ))
  refine (Ar.lt snd (list_length.comp (fst.comp g))).imp ?_
  refine (Ar.mem snd (snd.comp g)).neg.imp ?_
  exact Ar.eq (pad_comp.comp (hv.comp fst) snd) (pad_comp.comp (fst.comp g) snd)

theorem inside_ar {α : Type} [Primcodable α] {p : α → Pfx} {U : RealVar → α → Space}
    (hp : Computable p) (hu : AO U) :
    Ar (fun r z => inside (p z) (U r z)) := by
  unfold inside
  apply Ar.all
  exact (Ar.eq (list_length.comp snd) (list_length.comp (fst.comp (hp.comp fst)))).imp
    ((agrees_ar (hp.comp fst) snd).imp hu.cov)

theorem post_comp : Computable₂ post :=
  ((snd.comp snd).pair (list_cons.comp (fst.comp snd) (snd.comp fst))).to₂

theorem ok_ar (hr : RecursiveColumns col) :
    Ar (fun r (z : (ℕ × Pfx) × Move) => ok col r z.1.1 z.1.2 z.2) := by
  unfold ok
  refine (Ar.le (list_length.comp (fst.comp (snd.comp fst))) (fst.comp snd)).conj ?_
  refine (Ar.sub (Ar.atom hr)
    ((fst.comp snd).pair (fst.comp (unpair.comp (fst.comp fst))))).conj ?_
  refine (Ar.lt (fst.comp snd) (list_length.comp (snd.comp snd))).conj ?_
  exact (agrees_ar (snd.comp fst) (snd.comp snd)).conj
    (inside_ar (post_comp.comp (snd.comp fst) snd) (demands.sub (fst.comp fst)))

noncomputable def root (r : RealVar) : W := least (fun u => cyl u ⊆ table Unit r [] ())
noncomputable def move (col : ℕ → J) (r : RealVar) (n : ℕ) (p : Pfx) : Move :=
  least (ok col r n p)
noncomputable def walk (col : ℕ → J) (r : RealVar) : ℕ → Pfx :=
  Nat.rec ((root r, []) : Pfx) (fun n p => post p (move col r n p))
noncomputable def bits (col : ℕ → J) (r : RealVar) (n : ℕ) : ℕ :=
  (move col r n (walk col r n)).1
noncomputable def point (col : ℕ → J) (r : RealVar) : Cantor :=
  fun i => pad (walk col r (i+1)).1 i

theorem choice_ar (hr : RecursiveColumns col) :
    Fn (fun r (z : ℕ × Pfx) => move col r z.1 z.2) := by
  unfold move
  apply Fn.least
  exact ok_ar hr

theorem walk_ar (hr : RecursiveColumns col) : Fn (walk col) := by
  have h : Fn (fun r (_ : Unit) => root r) := by
    unfold root
    apply Fn.least
    exact (lookupOpen (const []) (const ())).cov
  unfold walk
  apply Fn.iter
  · exact h.pair (Fn.lift (const []))
  · exact (Fn.lift snd).map₂ (choice_ar hr) post_comp

theorem out_ar (hr : RecursiveColumns col) :
    Fn (fun r => assignment (point col r) (range (bits col r))) := by
  apply assignment_fn
  · exact (((walk_ar hr).sub succ).map fst).map₂ (Fn.lift Computable.id) pad_comp
  · exact ((choice_ar hr).comp ((Fn.lift Computable.id).pair (walk_ar hr))).map fst

theorem walks {c : Code} (h : WellFounded (Child c)) (hc : ColumnInfinite col)
    (r : RealVar) (e : table Unit r = update c (table Unit r))
    (hn : ¬IsMeagre (denote c h [])) :
    LocalFree col (range (bits col r)) ∧ cube (point col r) (range (bits col r)) ⊆ denote c h [] := by
  let P := walk col r
  let D (n : ℕ) := node (P n)
  let b := bits col r
  have H (n) : ok col r n (P n) (move col r n (P n)) := least_spec (possible hc r n _)
  have hb (n) : (D n).stop ≤ b n := (H n).1
  have lt (n) : b n < (D (n+1)).stop := (H n).2.2.1
  have fr (n) : (D (n+1)).free = insert (b n) (D n).free := by
    change (b n :: (P n).2).toFinset = _
    rw [List.toFinset_cons]
    rfl
  have st (n) : (D n).Extends (D (n+1)) := by
    refine ⟨(hb n).trans (lt n).le, ?_, ?_⟩
    · rw [fr]; exact Finset.subset_insert _ _
    · intro i hi hf
      have ne := (hi.trans_le (hb n)).ne
      exact ⟨by rw [fr]; simp [ne,hf],
        (H n).2.2.2.1 i hi (by simpa [D,node] using hf)⟩
  have chain (n m : ℕ) (hnm : n ≤ m) : (D n).Extends (D m) := by
    induction m, hnm using Nat.le_induction with
    | base => exact Node.Extends.refl _
    | succ j _ ih => exact ih.trans (st j)
  have mono : StrictMono b := strictMono_nat_of_lt_succ fun n => (lt n).trans_le (hb _)
  refine ⟨range_bits_locally_free col (columns_onto hc) mono.injective
    (fun n => (H n).2.1), ?_⟩
  intro x hx
  have allBox (n : ℕ) : x ∈ (D n).box := by
    intro i hi hf
    have hn' : i ∉ range b := by
      rintro ⟨m, rfl⟩
      rcases le_or_gt (m+1) n with hm | hm
      · exact hf ((chain _ _ hm).2.1 (by rw [fr]; exact Finset.mem_insert_self _ _))
      · exact (not_lt_of_ge ((chain n m (by omega)).1.trans (hb m))) hi
    have bnd : i < (D (i+1)).stop := lt_of_le_of_lt (mono.id_le i) (lt i)
    rw [hx i hn']
    change (D (i+1)).base i = (D n).base i
    rcases le_total n (i+1) with hn'' | hn''
    · exact ((chain _ _ hn'').2.2 i hi hf).2
    · exact ((chain _ _ hn'').2.2 i bnd (fun hi' => hf ((chain _ _ hn'').2.1 hi'))).2.symm
  have good (a : Addr) : x ∈ clean (table Unit r a ()) := by
    obtain ⟨n,rfl⟩ := addr_onto a
    exact (inside_iff _ _).mp (H n).2.2.2.2 (allBox (n+1))
  apply (correct h e good []).mpr
  apply least_spec (start h r e hn)
  intro i hi
  exact allBox 0 i hi (by change i ∉ ([] : List ℕ).toFinset; simp)

theorem effective {c : Code} (h : WellFounded (Child c)) (cc : Computable c)
    (hc : ColumnInfinite col) (hr : RecursiveColumns col) (hn : ¬IsMeagre (denote c h [])) :
    ∃ a F, LocalFree col F ∧ cube a F ⊆ denote c h [] ∧ Hyperarithmetic (assignment a F) := by
  obtain ⟨r, e, hyp⟩ := inner_history h (local_update c) (update_ar cc) _ (out_ar hr)
  exact ⟨_, _, (walks h hc r e hn).1, (walks h hc r e hn).2, hyp⟩

end Category
end InvariantsUniversality.JPCube.Effective
