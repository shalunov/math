import IU622Cardinal
import J821Statement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000

open IU16410 IU823FO IU622F Classical

noncomputable section
universe u
namespace IU884.Native
variable {M : Model.{u}}

private def tag : Nat → N M
  | 0 => 0
  | n+1 => S (tag n)

private theorem tag_lt {m n : Nat} (h : m < n) : tag (M:=M) m < tag n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : m = n
    · subst m
      exact next _
    · exact IU823FO.trans (ih (by omega)) (next _)

@[local simp] private theorem tag_eq (m n : Nat) : tag (M:=M) m = tag n ↔ m = n := by
  refine ⟨fun h => ?_,fun h => congrArg tag h⟩
  rcases Nat.lt_trichotomy m n with a|a|a
  · exact (ne_of_lt (tag_lt (M:=M) a) h).elim
  · exact a
  · exact (ne_of_lt (tag_lt (M:=M) a) h.symm).elim

@[local simp] private theorem cp_eq (i j k l : N M) :
    cp i j = cp k l ↔ i = k ∧ j = l :=
  ⟨cp_inj,fun ⟨a,b⟩ => by rw [a,b]⟩

private def leaf (j k w : N M) := cp (tag 0) (cp j (cp k w))
private def noOpen (j k : N M) := cp (tag 1) (cp j k)
private def row (j : N M) := cp (tag 2) j
private def negative (M : Model.{u}) := cp (tag 3) (0 : N M)
def root (M : Model.{u}) := cp (tag 4) (0 : N M)

/-- The exact §821 normal form: marked word leaves; one NOR node per
open and per row; two outer NOR nodes. Every number is internal. -/
def Child (C : Real M) (i x y : N M) : Prop :=
  (∃ j k w, x = leaf j k w ∧ y = noOpen j k ∧ IU821FO.Mark C (cp i (cp j k)) w) ∨
  (∃ j k, x = noOpen j k ∧ y = row j) ∨
  (∃ j, x = row j ∧ y = negative M) ∨
  (x = negative M ∧ y = root M)

private theorem child_def {Γ : Type u} {A : Ctx M Γ}
    {C : Γ → Real M} {i x y : Γ → N M}
    (hc : RV A C) (hi : Num A i) (hx : Num A x) (hy : Num A y) :
    D A (fun a => Child (C a) (i a) (x a) (y a)) := by
  unfold Child leaf noOpen row negative root IU821FO.Mark
  fw
  exact hc.up.up.up

private theorem child_leaf (C : Real M) (i j k w x : N M) : ¬ Child C i x (leaf j k w) := by
  simp [Child, leaf, noOpen, row, negative, root]

private theorem child_open (C : Real M) (i j k x : N M) :
    Child C i x (noOpen j k) ↔ ∃ w, x = leaf j k w ∧ IU821FO.Mark C (cp i (cp j k)) w := by
  simp [Child, leaf, noOpen, row, negative, root, and_assoc, and_comm]

private theorem child_row (C : Real M) (i j x : N M) :
    Child C i x (row j) ↔ ∃ k, x = noOpen j k := by
  simp [Child, leaf, noOpen, row, negative, root]

private theorem child_negative (C : Real M) (i x : N M) :
    Child C i x (negative M) ↔ ∃ j, x = row j := by
  simp [Child, leaf, noOpen, row, negative, root]

private theorem child_root (C : Real M) (i x : N M) :
    Child C i x (root M) ↔ x = negative M := by
  simp [Child, leaf, noOpen, row, negative, root]

private def depth (x : N M) : Nat :=
  if lo x = tag 4 then 4 else if lo x = tag 3 then 3 else
  if lo x = tag 2 then 2 else if lo x = tag 1 then 1 else 0

private theorem depth_lt {C : Real M} {i x y : N M} (h : Child C i x y) :
    depth x < depth y := by
  rcases h with ⟨j,k,w,rfl,rfl,_⟩|⟨j,k,rfl,rfl⟩|⟨j,rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [depth, leaf, noOpen, row, negative, root]

/-- Built by Separation from an actual bound in this model, not an
external set of codes and not a supplied Borel tree. -/
theorem child_graph (C : Real M) (i : N M) :
    ∃ R, (native M).sub R (IU622.box (native M) M.omega M.omega) ∧
      (∀ z, M.mem z R → ∃ x y : N M, z = M.ordered x.v y.v) ∧
      ∀ x y : N M, M.atPair R x.v y.v ↔ Child C i x y := by
  let p := fun z => ∃ x y : N M, z = M.ordered x.v y.v ∧ Child C i x y
  have dp : D (base M) p := by
    unfold p
    apply D.exN
    apply D.exN
    apply D.and
    · fw
    · exact child_def (RV.const C) (Num.const i) (Num.norm (V.last _)).up (Num.norm (V.last _))
  obtain ⟨R,hR⟩ := sep (IU622.box (native M) M.omega M.omega) dp
  refine ⟨R,fun z hz => ((hR z).mp hz).1,?_,?_⟩
  · intro z hz
    obtain ⟨_,x,y,e,_⟩ := (hR z).mp hz
    exact ⟨x,y,e⟩
  intro x y
  constructor
  · intro xy
    obtain ⟨_,x',y',e,h⟩ := (hR _).mp xy
    obtain ⟨a,b⟩ := op_inj e
    obtain rfl := N.ext a
    obtain rfl := N.ext b
    exact h
  · exact fun h => (hR _).mpr ⟨IU622.box_mem (IU622F.zf M) x.ok y.ok,x,y,rfl,h⟩

/-- All internal nonempty subsets have a child-minimal member. Only
the five tags, not the model's natural numbers, are externally finite. -/
theorem tree_minimum (C : Real M) (i : N M) {B : M.obj}
    (sub : (native M).sub B M.omega) (ne : B ≠ M.empty) :
    ∃ x : N M, M.mem x.v B ∧ ∀ y : N M, M.mem y.v B → ¬ Child C i y x := by
  have existsMember : ∃ z, M.mem z B := by
    apply Classical.byContradiction
    intro h
    exact ne (M.ext _ _ fun y => ⟨fun m => (h ⟨y,m⟩).elim,fun m => (M.empty_spec y m).elim⟩)
  obtain ⟨z,hz⟩ := existsMember
  let x : N M := ⟨z,sub _ hz⟩
  suffices ∀ n x, depth x = n → M.mem x.v B →
      ∃ v : N M, M.mem v.v B ∧ ∀ y : N M, M.mem y.v B → ¬ Child C i y v by
    exact this _ x rfl hz
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x eq hx
    by_cases has : ∃ y : N M, M.mem y.v B ∧ Child C i y x
    · obtain ⟨y,hy,edge⟩ := has
      exact ih (depth y) (eq ▸ depth_lt edge) y rfl hy
    · exact ⟨x,hx,fun y hy e => has ⟨y,hy,e⟩⟩

/-- A leaf readout uses the actual §821 word predicate, not an
assumed relation about completed null sets or representative choice. -/
def LeafReads (a : Real M) (x : N M) : Prop :=
  ∃ j k w, x = leaf j k w ∧ IU821FO.InCyl a w
def IsLeaf (x : N M) : Prop := ∃ j k w, x = leaf j k w
def LocalTruth (C : Real M) (i : N M) (a : Real M) (v : M.obj) : Prop :=
  ∀ x : N M, M.mem x.v v ↔ LeafReads a x ∨
    (¬ IsLeaf x ∧ ∀ y : N M, Child C i y x → ¬ M.mem y.v v)

/-- Local NOR evaluation yields the literal original §821 bit readout.
There is no loss when a selected open row has no marked word. -/
theorem root_reads (C : Real M) (i : N M) (a : Real M) (v : M.obj)
    (ev : LocalTruth C i a v) :
    M.mem (root M).v v ↔ ∃ j, ∀ k, IU821FO.OpenAt C (cp i (cp j k)) a := by
  have nor (node : N M) (hnode : ¬ IsLeaf node) :
      M.mem node.v v ↔ ∀ y, Child C i y node → ¬ M.mem y.v v := by
    refine (ev node).trans ⟨?_,fun ht => .inr ⟨hnode,ht⟩⟩
    rintro (⟨j,k,w,h,_⟩|⟨_,ht⟩)
    · exact (hnode ⟨j,k,w,h⟩).elim
    · exact ht
  have leafEq (j k w : N M) : M.mem (leaf j k w).v v ↔ IU821FO.InCyl a w := by
    rw [ev (leaf j k w)]
    simp [LeafReads, IsLeaf, leaf]
    exact ⟨fun ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩ => h,fun h => ⟨j,k,w,⟨rfl,rfl,rfl⟩,h⟩⟩
  have noOpenEq (j k : N M) :
      M.mem (noOpen j k).v v ↔ ¬ IU821FO.OpenAt C (cp i (cp j k)) a := by
    rw [nor _ (by simp [IsLeaf, leaf, noOpen])]
    constructor
    · rintro h ⟨w,hw,ha⟩
      exact h _ ((child_open ..).mpr ⟨w,rfl,hw⟩) ((leafEq j k w).mpr ha)
    · intro h x hx hv
      obtain ⟨w,rfl,hw⟩ := (child_open ..).mp hx
      exact h ⟨w,hw,(leafEq j k w).mp hv⟩
  have rowEq (j : N M) : M.mem (row j).v v ↔ ∀ k, IU821FO.OpenAt C (cp i (cp j k)) a := by
    rw [nor _ (by simp [IsLeaf, leaf, row])]
    constructor
    · intro h k
      apply Classical.byContradiction
      exact fun e => h _ ((child_row ..).mpr ⟨k,rfl⟩) ((noOpenEq j k).mpr e)
    · intro h x hx hv
      obtain ⟨k,rfl⟩ := (child_row ..).mp hx
      exact (noOpenEq _ _).mp hv (h k)
  have negEq : M.mem (negative M).v v ↔ ¬ ∃ j, ∀ k, IU821FO.OpenAt C (cp i (cp j k)) a := by
    rw [nor _ (by simp [IsLeaf, leaf, negative])]
    constructor
    · rintro h ⟨j,hj⟩
      exact h _ ((child_negative ..).mpr ⟨j,rfl⟩) ((rowEq j).mpr hj)
    · intro h x hx hv
      obtain ⟨j,rfl⟩ := (child_negative ..).mp hx
      exact h ⟨j,(rowEq j).mp hv⟩
  rw [nor _ (by simp [IsLeaf, leaf, root])]
  constructor
  · intro h
    apply Classical.byContradiction
    exact fun bad => h _ ((child_root ..).mpr rfl) (negEq.mpr bad)
  · intro h x hx hv
    obtain rfl := (child_root ..).mp hx
    exact negEq.mp hv h

private def Shaped (x : N M) : Prop :=
  IsLeaf x ∨ (∃ j k, x = noOpen j k) ∨ (∃ j, x = row j) ∨
    x = negative M ∨ x = root M

private def TruthAt (C : Real M) (i : N M) (a : Real M) (x : N M) : Prop :=
  LeafReads a x ∨
  (∃ j k, x = noOpen j k ∧ ¬ IU821FO.OpenAt C (cp i (cp j k)) a) ∨
  (∃ j, x = row j ∧ ∀ k, IU821FO.OpenAt C (cp i (cp j k)) a) ∨
  (x = negative M ∧ ¬ ∃ j, ∀ k, IU821FO.OpenAt C (cp i (cp j k)) a) ∨
  (x = root M ∧ ∃ j, ∀ k, IU821FO.OpenAt C (cp i (cp j k)) a) ∨
  ¬ Shaped x

private theorem truth_def (C : Real M) (i : N M) (a : Real M) :
    D (base M) (fun x => TruthAt C i a (asN M x)) := by
  unfold TruthAt Shaped LeafReads IsLeaf leaf noOpen row negative root
    IU821FO.OpenAt IU821FO.Mark IU821FO.InCyl
  fw
  all_goals exact (RV.const a).bit.call (Num.norm (V.last _))

/-- An actual internal valuation exists by Separation. The normal
form uses no external choice of a Borel code for each truth value. -/
theorem valuation (C : Real M) (i : N M) (a : Real M) :
    ∃ v, (native M).sub v M.omega ∧ LocalTruth C i a v := by
  obtain ⟨v,hv⟩ := sep M.omega (truth_def C i a)
  have val (x : N M) : M.mem x.v v ↔ TruthAt C i a x := by
    rw [hv,asN_v,and_iff_right x.ok]
  have lval (j k w : N M) : M.mem (leaf j k w).v v ↔ IU821FO.InCyl a w := by
    rw [val]
    simp [TruthAt, Shaped, LeafReads, IsLeaf, leaf, noOpen, row, negative, root]
    exact ⟨fun ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩ => h,fun h => ⟨j,k,w,⟨rfl,rfl,rfl⟩,h⟩⟩
  have oval (j k : N M) : M.mem (noOpen j k).v v ↔ ¬ IU821FO.OpenAt C (cp i (cp j k)) a := by
    rw [val]
    simp [TruthAt, Shaped, LeafReads, IsLeaf, leaf, noOpen, row, negative, root]
    exact ⟨fun ⟨_,_,⟨rfl,rfl⟩,n⟩ => n,fun h => ⟨j,k,⟨rfl,rfl⟩,h⟩⟩
  have rval (j : N M) : M.mem (row j).v v ↔ ∀ k, IU821FO.OpenAt C (cp i (cp j k)) a := by
    rw [val]
    simp [TruthAt, Shaped, LeafReads, IsLeaf, leaf, noOpen, row, negative, root]
  have nval : M.mem (negative M).v v ↔ ¬ ∃ j, ∀ k, IU821FO.OpenAt C (cp i (cp j k)) a := by
    rw [val]
    simp [TruthAt, Shaped, LeafReads, IsLeaf, leaf, noOpen, row, negative, root]
  have tval : M.mem (root M).v v ↔ ∃ j, ∀ k, IU821FO.OpenAt C (cp i (cp j k)) a := by
    rw [val]
    simp [TruthAt, Shaped, LeafReads, IsLeaf, leaf, noOpen, row, negative, root]
  refine ⟨v,fun _ h => ((hv _).mp h).1,?_⟩
  intro x
  by_cases hh : Shaped x
  · rcases hh with ⟨j,k,w,rfl⟩|⟨j,k,rfl⟩|⟨j,rfl⟩|rfl|rfl
    · rw [lval]
      simp [LeafReads, IsLeaf, leaf]
      exact ⟨fun h => ⟨j,k,w,⟨rfl,rfl,rfl⟩,h⟩,fun ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩ => h⟩
    · rw [oval]
      have notL : ¬ IsLeaf (noOpen j k) := by simp [IsLeaf, leaf, noOpen]
      have notR : ¬ LeafReads a (noOpen j k) := fun ⟨u,v,w,e,_⟩ => notL ⟨u,v,w,e⟩
      simp only [notL, notR, false_or, not_false_eq_true, true_and]
      constructor
      · intro h y hy my
        obtain ⟨w,rfl,m⟩ := (child_open ..).mp hy
        exact h ⟨w,m,(lval _ _ _).mp my⟩
      · rintro h ⟨w,m,ina⟩
        exact h _ ((child_open ..).mpr ⟨w,rfl,m⟩) ((lval _ _ _).mpr ina)
    · rw [rval]
      have notL : ¬ IsLeaf (row j) := by simp [IsLeaf, leaf, row]
      have notR : ¬ LeafReads a (row j) := fun ⟨u,v,w,e,_⟩ => notL ⟨u,v,w,e⟩
      simp only [notL, notR, false_or, not_false_eq_true, true_and]
      constructor
      · intro h y hy my
        obtain ⟨k,rfl⟩ := (child_row ..).mp hy
        exact (oval _ _).mp my (h k)
      · intro h k
        apply Classical.byContradiction
        exact fun e => h _ ((child_row ..).mpr ⟨k,rfl⟩) ((oval _ _).mpr e)
    · rw [nval]
      have notL : ¬ IsLeaf (negative M) := by simp [IsLeaf, leaf, negative]
      have notR : ¬ LeafReads a (negative M) := fun ⟨u,v,w,e,_⟩ => notL ⟨u,v,w,e⟩
      simp only [notL, notR, false_or, not_false_eq_true, true_and]
      constructor
      · intro h y hy my
        obtain ⟨j,rfl⟩ := (child_negative ..).mp hy
        exact h ⟨j,(rval _).mp my⟩
      · rintro h ⟨j,hj⟩
        exact h _ ((child_negative ..).mpr ⟨j,rfl⟩) ((rval _).mpr hj)
    · rw [tval]
      have notL : ¬ IsLeaf (root M) := by simp [IsLeaf, leaf, root]
      have notR : ¬ LeafReads a (root M) := fun ⟨u,v,w,e,_⟩ => notL ⟨u,v,w,e⟩
      simp only [notL, notR, false_or, not_false_eq_true, true_and]
      constructor
      · intro h y hy my
        obtain rfl := (child_root ..).mp hy
        exact nval.mp my h
      · intro h
        apply Classical.byContradiction
        exact fun bad => h _ ((child_root ..).mpr rfl) (nval.mpr bad)
  · have noleaf : ¬ IsLeaf x := fun h => hh (.inl h)
    have has : M.mem x.v v := (val _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh)))))
    constructor
    · intro _
      refine .inr ⟨noleaf,fun y edge => ?_⟩
      exfalso
      apply hh
      rcases edge with ⟨j,k,w,_,eq,_⟩|⟨j,k,_,eq⟩|⟨j,_,eq⟩|⟨_,eq⟩
      · exact .inr (.inl ⟨j,k,eq⟩)
      · exact .inr (.inr (.inl ⟨j,eq⟩))
      · exact .inr (.inr (.inr (.inl eq)))
      · exact .inr (.inr (.inr (.inr eq)))
    · exact fun _ => has

theorem populated_readout (C : Real M) (i : N M) (a : Real M) :
    ∃ v, (native M).sub v M.omega ∧ LocalTruth C i a v ∧
      (M.mem (root M).v v ↔ ∃ j, ∀ k, IU821FO.OpenAt C (cp i (cp j k)) a) := by
  obtain ⟨v,hv,ev⟩ := valuation C i a
  exact ⟨v,hv,ev,root_reads C i a v ev⟩

/-- An actual finite leaf restriction contains exactly the one positions
of the coded word below its own internal length. -/
def PrefixPattern (w : N M) (r : M.obj) : Prop :=
  ∀ x, M.mem x r ↔ ∃ k : N M, x = k.v ∧ k < lo w ∧ bool (look w k) = 1

private theorem pattern_def {Γ : Type u} {A : Ctx M Γ}
    {w : Γ → N M} {r : Γ → M.obj}
    (hw : Num A w) (hr : V A r) :
    D A (fun a => PrefixPattern (w a) (r a)) := by
  unfold PrefixPattern
  fw

theorem pattern_exists (w : N M) : ∃ r, PrefixPattern w r := by
  let p := fun z => ∃ k : N M, z = k.v ∧ k < lo w ∧ bool (look w k) = 1
  have d : D (base M) p := by unfold p; fw
  obtain ⟨r,hr⟩ := sep M.omega d
  exact ⟨r,fun x => (hr x).trans
    ⟨And.right,fun h => ⟨(by obtain ⟨k,e,_⟩ := h; rw [e]; exact k.ok),h⟩⟩⟩

theorem pattern_unique {w : N M} {r s : M.obj}
    (h : PrefixPattern w r) (k : PrefixPattern w s) : r = s :=
  M.ext _ _ (fun x => (h x).trans (k x).symm)

private theorem pattern_sub {w : N M} {r : M.obj} (h : PrefixPattern w r) :
    (native M).sub r (lo w).v := by
  intro x hx
  obtain ⟨k,rfl,hk,_⟩ := (h _).mp hx
  exact hk

private theorem mem_bit (a : Real M) (k : N M) : M.mem k.v a.v ↔ bit a k = 1 := by
  unfold bit
  by_cases h : M.mem k.v a.v <;> simp [h,Ne.symm nz]

/-- The original §884 restriction predicate is the literal two-set
intersection. This identifies it with the published §821 word test. -/
theorem cylinder_restriction {a : Real M} {w : N M} {r : M.obj}
    (h : PrefixPattern w r) :
    IU821FO.InCyl a w ↔ ∀ x, M.mem x r ↔ M.mem x a.v ∧ M.mem x (lo w).v := by
  constructor
  · intro b x
    constructor
    · intro hx
      obtain ⟨k,rfl,hk,bk⟩ := (h _).mp hx
      exact ⟨(mem_bit _ _).mpr ((b _ hk).trans bk),hk⟩
    · rintro ⟨ha,hn⟩
      let k : N M := ⟨x,a.sub _ ha⟩
      exact (h _).mpr ⟨k,rfl,hn,(b _ hn).symm.trans ((mem_bit a k).mp ha)⟩
  · intro b k hk
    have eq : bit a k = 1 ↔ bool (look w k) = 1 := by
      rw [← mem_bit]
      constructor
      · intro ha
        obtain ⟨j,e,_,hj⟩ := (h _).mp ((b _).mpr ⟨ha,hk⟩)
        obtain rfl := N.ext e
        exact hj
      · intro hk'
        exact ((b _).mp ((h _).mpr ⟨k,rfl,hk,hk'⟩)).1
    have bcase : bool (look w k) = 0 ∨ bool (look w k) = 1 := by
      unfold IU823FO.bool
      split <;> simp
    rcases bcase with c|c
    · have no : ¬ M.mem k.v a.v := fun yes => nz ((eq.mp ((mem_bit _ _).mp yes)).symm.trans c)
      simp [bit,no,c]
    · exact (eq.mpr c).trans c.symm

/-- Label graph for cylinder leaves, with actual internal word restrictions. -/
theorem cylinder_labels (M : Model.{u}) :
    ∃ L, (native M).sub L (IU622.box (native M) M.omega
        (IU622.box (native M) M.omega (M.power M.omega))) ∧
      (∀ z, M.mem z L → ∃ j k w : N M, ∃ r, PrefixPattern w r ∧
        z = M.ordered (leaf j k w).v (M.ordered (lo w).v r)) ∧
      ∀ x : N M, ∀ p, M.atPair L x.v p ↔
        ∃ j k w : N M, ∃ r, x = leaf j k w ∧ PrefixPattern w r ∧
          p = M.ordered (lo w).v r := by
  let P := fun z => ∃ j k w : N M, ∃ r, PrefixPattern w r ∧
    z = M.ordered (leaf j k w).v (M.ordered (lo w).v r)
  have defP : D (base M) P := by
    unfold P
    apply D.exN
    apply D.exN
    apply D.exN
    apply D.ex
    apply D.and
    · exact pattern_def (Num.norm (V.last _)).up (V.last _)
    · unfold leaf
      fw
  obtain ⟨L,hL⟩ := sep (IU622.box (native M) M.omega
      (IU622.box (native M) M.omega (M.power M.omega))) defP
  refine ⟨L,fun x hx => ((hL _).mp hx).1,fun x hx => ((hL x).mp hx).2,?_⟩
  intro x p
  constructor
  · intro h
    obtain ⟨_,j,k,w,r,hr,e⟩ := (hL _).mp h
    obtain ⟨a,b⟩ := op_inj e
    exact ⟨j,k,w,r,N.ext a,hr,b⟩
  · rintro ⟨j,k,w,r,rfl,hr,rfl⟩
    have sub : (native M).sub r M.omega := fun y hy =>
      (IU622.nat_sub (IU622F.zf M)) _ (lo w).ok _ (pattern_sub hr y hy)
    exact (hL _).mpr ⟨IU622.box_mem (IU622F.zf M) (leaf j k w).ok
      (IU622.box_mem (IU622F.zf M) (lo w).ok ((M.power_spec _ _).mpr sub)),j,k,w,r,hr,rfl⟩

/-- Near-original normal form certificate on the public membership
model: both child and leaf-label graphs, finite-depth internal
well-foundedness, exact cylinder readback, and internal valuation. -/
theorem compiled_readout (C : Real M) (i : N M) :
    ∃ R L code,
      code = M.ordered M.omega (M.ordered R (M.ordered L (root M).v)) ∧
      (∀ e, M.mem e R → ∃ x y : N M, e = M.ordered x.v y.v) ∧
      (∀ x y : N M, M.atPair R x.v y.v ↔ Child C i x y) ∧
      (∀ B, (native M).sub B M.omega → B ≠ M.empty →
        ∃ x : N M, M.mem x.v B ∧ ∀ y : N M, M.mem y.v B → ¬ M.atPair R y.v x.v) ∧
      (∀ x p q, M.atPair L x p → M.atPair L x q → p = q) ∧
      (∀ e, M.mem e L → ∃ j k w : N M, ∃ r, PrefixPattern w r ∧
        e = M.ordered (leaf j k w).v (M.ordered (lo w).v r)) ∧
      (∀ x : N M, ∀ a : Real M,
        LeafReads a x ↔ ∃ n r, M.atPair L x.v (M.ordered n r) ∧
          ∀ z, M.mem z r ↔ M.mem z a.v ∧ M.mem z n) ∧
      ∀ a : Real M, ∃ v, (native M).sub v M.omega ∧
        (∀ x : N M, M.mem x.v v ↔
          (∃ n r, M.atPair L x.v (M.ordered n r) ∧
            ∀ z, M.mem z r ↔ M.mem z a.v ∧ M.mem z n) ∨
          ((¬∃ p, M.atPair L x.v p) ∧
            ∀ y : N M, M.atPair R y.v x.v → ¬ M.mem y.v v)) ∧
        (M.mem (root M).v v ↔ ∃ j, ∀ k, IU821FO.OpenAt C (cp i (cp j k)) a) := by
  obtain ⟨R,_,rshape,edge⟩ := child_graph C i
  obtain ⟨L,_,lshape,label⟩ := cylinder_labels M
  have hleaves (x : N M) : IsLeaf x ↔ ∃ p, M.atPair L x.v p := by
    constructor
    · rintro ⟨j,k,w,rfl⟩
      obtain ⟨r,hr⟩ := pattern_exists w
      exact ⟨_,(label _ _).mpr ⟨j,k,w,r,rfl,hr,rfl⟩⟩
    · rintro ⟨p,hp⟩
      obtain ⟨j,k,w,_,e,_,_⟩ := (label _ _).mp hp
      exact ⟨j,k,w,e⟩
  have read (x : N M) (a : Real M) :
      LeafReads a x ↔ ∃ n r, M.atPair L x.v (M.ordered n r) ∧
         ∀ z, M.mem z r ↔ M.mem z a.v ∧ M.mem z n := by
    constructor
    · rintro ⟨j,k,w,rfl,h⟩
      obtain ⟨r,hr⟩ := pattern_exists w
      exact ⟨_,r,(label _ _).mpr ⟨j,k,w,r,rfl,hr,rfl⟩,(cylinder_restriction hr).mp h⟩
    · rintro ⟨n,r,h,hr⟩
      obtain ⟨j,k,w,r',e,hd,g⟩ := (label _ _).mp h
      obtain ⟨rfl,rfl⟩ := op_inj g
      exact ⟨j,k,w,e,(cylinder_restriction hd).mpr hr⟩
  refine ⟨R,L,_,rfl,rshape,edge,?_,?_,lshape,read,?_⟩
  · intro B sub ne
    obtain ⟨x,hx,h⟩ := tree_minimum C i sub ne
    exact ⟨x,hx,fun y hy e => h y hy ((edge _ _).mp e)⟩
  · intro x p q hp hq
    obtain ⟨j,k,w,r,h,e⟩ := lshape _ hp
    obtain ⟨j',k',w',r',h',e'⟩ := lshape _ hq
    obtain ⟨ex,rfl⟩ := op_inj e
    obtain ⟨ex',rfl⟩ := op_inj e'
    have c : leaf j k w = leaf j' k' w' := N.ext (ex.symm.trans ex')
    have eq : w = w' := (cp_inj (cp_inj (cp_inj c).2).2).2
    subst w'
    rw [pattern_unique h h']
  · intro a
    obtain ⟨v,sub,ev,rootRead⟩ := populated_readout C i a
    refine ⟨v,sub,fun x => (ev x).trans ?_,rootRead⟩
    rw [read x a,hleaves x]
    apply or_congr Iff.rfl
    apply and_congr_right
    intro _
    exact forall_congr' (fun y => imp_congr_left (edge _ _).symm)

def ExactEdges (C : Real M) (i : N M) (R : M.obj) : Prop :=
  ∀ z, M.mem z R ↔ ∃ x y : N M, z = M.ordered x.v y.v ∧ Child C i x y

private theorem edge_def {Γ : Type u} {A : Ctx M Γ}
    {C : Γ → Real M} {i : Γ → N M} {R : Γ → M.obj}
    (hc : RV A C) (hi : Num A i) (hR : V A R) :
    D A (fun a => ExactEdges (C a) (i a) (R a)) := by
  unfold ExactEdges
  apply D.all
  apply D.iff ((V.last A).mem hR.up)
  apply D.exN
  apply D.exN
  apply D.and
  · fw
  · exact child_def hc.up.up.up hi.up.up.up
      (Num.norm (V.last _)).up (Num.norm (V.last _))

private theorem exact_edges_exists (C : Real M) (i : N M) : ∃ R, ExactEdges C i R := by
  obtain ⟨R,_,rs,edge⟩ := child_graph C i
  refine ⟨R,fun z => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨x,y,rfl⟩ := rs _ h
    exact ⟨x,y,rfl,(edge _ _).mp h⟩
  · rintro ⟨x,y,rfl,e⟩
    exact (edge _ _).mpr e

private theorem exact_edges_unique {C : Real M} {i : N M} {R S : M.obj}
    (h : ExactEdges C i R) (k : ExactEdges C i S) : R = S :=
  M.ext _ _ fun x => (h x).trans (k x).symm

/-- Fixed-depth Borel code sequence for all selector output bits at
once. The graph of codes belongs to M by actual Replacement, not by
an external choice of an R for each bit. -/
theorem uniform_code_bank (C : Real M) :
    ∃ L bank,
      (∀ z, M.mem z L → ∃ j k w r, PrefixPattern w r ∧
        z = M.ordered (leaf j k w).v (M.ordered (lo w).v r)) ∧
      (∀ x : N M, ∀ p, M.atPair L x.v p ↔
        ∃ j k w : N M, ∃ r, x = leaf j k w ∧ PrefixPattern w r ∧
          p = M.ordered (lo w).v r) ∧
      (∀ z, M.mem z bank ↔ ∃ i : N M, ∃ R, ExactEdges C i R ∧
        z = M.ordered i.v (M.ordered M.omega (M.ordered R (M.ordered L (root M).v)))) ∧
      (∀ i : N M, ∃ c, M.atPair bank i.v c ∧
        ∀ c', M.atPair bank i.v c' → c' = c) := by
  obtain ⟨L,_,ls,label⟩ := cylinder_labels M
  let R := fun i : N M => pick M.empty (ExactEdges C i)
  have ex (i : N M) : ExactEdges C i (R i) := by
    obtain ⟨r,hr⟩ := exact_edges_exists C i
    unfold R
    rw [pick_spec (b:=M.empty) hr (fun _ h => exact_edges_unique h hr)]
    exact hr
  let code := fun i : N M => M.ordered M.omega (M.ordered (R i) (M.ordered L (root M).v))
  have df : V (base M) (fun x => R (asN M x)) := by
    apply V.pick (r:=fun x r => ExactEdges C (asN M x) r) (V.const _)
    exact edge_def (RV.const C) (Num.norm (V.root M)).up (V.last _)
  have dc : V (base M) (fun x => M.ordered x (code (asN M x))) := by
    unfold code
    exact (V.root _).ord ((V.const _).ord (df.ord (V.const _)))
  obtain ⟨bank,hb⟩ := replace M.omega dc
  have e (z : M.obj) : M.mem z bank ↔ ∃ i : N M, ∃ r, ExactEdges C i r ∧
        z = M.ordered i.v (M.ordered M.omega (M.ordered r (M.ordered L (root M).v))) := by
    rw [hb]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,_,ex _,by rw [asN_v (⟨x,hx⟩ : N M)]⟩
    · rintro ⟨i,r,hr,rfl⟩
      refine ⟨i.v,i.ok,?_⟩
      rw [asN_v,exact_edges_unique hr (ex i)]
  refine ⟨L,bank,ls,label,e,?_⟩
  intro i
  refine ⟨code i,(e _).mpr ⟨i,_,ex i,rfl⟩,?_⟩
  intro c hc
  obtain ⟨j,r,hr,g⟩ := (e _).mp hc
  obtain ⟨ij,rfl⟩ := op_inj g
  obtain rfl := N.ext ij
  exact congrArg (fun s => M.ordered M.omega (M.ordered s (M.ordered L (root M).v)))
    (exact_edges_unique hr (ex i))

set_option pp.fullNames true in
#print axioms child_graph
set_option pp.fullNames true in
#print axioms tree_minimum
set_option pp.fullNames true in
#print axioms root_reads
set_option pp.fullNames true in
#print axioms valuation
set_option pp.fullNames true in
#print axioms populated_readout
set_option pp.fullNames true in
#print axioms pattern_exists
set_option pp.fullNames true in
#print axioms cylinder_restriction
set_option pp.fullNames true in
#print axioms cylinder_labels
set_option pp.fullNames true in
#print axioms compiled_readout
set_option pp.fullNames true in
#print axioms uniform_code_bank
#check compiled_readout
#check uniform_code_bank

end IU884.Native
