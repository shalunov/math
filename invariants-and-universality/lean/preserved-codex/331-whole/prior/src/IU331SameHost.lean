module

public import IU331Join

/-!
# Same-copy projections for §3.3.1

The ordinary conversions are on the carriers of the public §3.1.1 theorem.
All statements about one given output use its very same injection.
-/

@[expose] public section
noncomputable section

namespace InvariantsUniversality.Universal.SameHost
open InvariantsUniversality.Palette InvariantsUniversality.Layer Set

local instance optionTape : MeasurableSpace (Option C) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0} C) inferInstance

abbrev Tape := ℕ → Option C
def values (p : Tape) : Set C := {x | ∃ j, p j = some x}

def pack (p : ListCode) : Tape := fun j => if (p j).1 then some (p j).2 else none
def unpack (p : Tape) : ListCode := fun j => Sum.elim (fun r => (true,r))
  (fun _ => (false,fun _ => false)) (Equiv.optionEquivSumPUnit.{0} C (p j))

theorem mPack : Measurable pack := by
  refine .of_eval fun j => ?_
  apply measurable_comap_iff.mpr
  have h : (Equiv.optionEquivSumPUnit.{0} C) ∘ (fun p : ListCode => pack p j) =
      fun p => if (p j).1 then Sum.inl (p j).2 else Sum.inr PUnit.unit := by
    funext p
    simp only [Function.comp_apply,pack]
    split <;> rfl
  rw [h]
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j).fst measurable_const)
    (measurable_inl.comp (measurable_pi_apply j).snd) measurable_const

theorem mUnpack : Measurable unpack := by
  have a : Measurable (fun r : C => (true,r)) := measurable_const.prodMk measurable_id
  have b : Measurable (fun _ : PUnit.{1} => (false,fun _ : ℕ => false)) := measurable_const
  exact .of_eval fun j => (a.sumElim b).comp
    ((comap_measurable (Equiv.optionEquivSumPUnit.{0} C)).comp (measurable_pi_apply j))

theorem values_pack (p : ListCode) : values (pack p) = listed p := by
  ext r
  simp only [values,listed,pack,mem_ofPred_eq]
  exact exists_congr fun j => by cases h : (p j).1 <;> simp

theorem listed_unpack (p : Tape) : listed (unpack p) = values p := by
  ext r
  simp only [values,listed,unpack,mem_ofPred_eq]
  exact exists_congr fun j => by
    cases h : p j <;> simp [Equiv.optionEquivSumPUnit]

theorem tape_count (p : Tape) : (values p).Countable :=
  listed_unpack p ▸ (asHat (unpack p)).property

def hat (p : Tape) : Xhat := ⟨values p,tape_count p⟩

/-- Change blank conventions on the incoming and outgoing sides of the
one given lift. This includes the empty and finite inputs. -/
theorem copyLift (e : Xhat ↪ X) (l : Tape → Tape) (ml : Measurable l)
    (el : ∀ p, values (l p) = (e (hat p)).val) :
    Measurable (unpack ∘ l ∘ pack) ∧
      ∀ p, listed ((unpack ∘ l ∘ pack) p) = (e (asHat p)).val := by
  refine ⟨mUnpack.comp (ml.comp mPack),fun p => ?_⟩
  have h : hat (pack p) = asHat p := Subtype.ext (values_pack p)
  rw [Function.comp_apply,Function.comp_apply,listed_unpack,el,h]

/-- The genuine one-coordinate list lift is total on padded tuples,
including tuples with a finite range, where no value is prescribed. -/
theorem observation (g : X → Xhat) (l : Enum → ListCode) (ml : Measurable l)
    (el : ∀ p, listed (l p) = (g (asX p)).val) :
    ∃ L : (Fin 1 → Tape) → Tape, Measurable L ∧
      ∀ {q : Fin 1 → Tape} {z : Tuple 1}, (∀ i, values (q i) = (z i).val) →
        values (L q) = (g (z 0)).val := by
  obtain ⟨b,mb,hb⟩ := (MeasurableEmbedding.subtype_coe enum_borel).exists_measurable_extend
    ml (fun _ => ⟨blank⟩)
  refine ⟨fun q => pack (b (unpack (q 0))),
    mPack.comp (mb.comp (mUnpack.comp (measurable_pi_apply 0))),?_⟩
  intro q z h
  have k := (listed_unpack (q 0)).trans (h 0)
  let p : Enum := ⟨_,k.symm ▸ (z 0).property.2⟩
  have e : asX p = z 0 := Subtype.ext k
  exact (values_pack _).trans ((congrArg listed (congrFun hb p)).trans
    ((el p).trans (congrArg (fun x => (g x).val) e)))

variable {n : ℕ}

/-- A test given on infinite enumerations has measurable fibers on the
full padded product. The range guard excludes every invalid coordinate. -/
theorem readable {T : Type*} (g : Tuple n → T) (hc : (range g).Countable)
    (hg : ∀ d, MeasurableSet (fiber asX g d)) :
    (range g).Countable ∧ ∀ d, MeasurableSet
      {q : Fin n → Tape | ∃ z : Tuple n, (∀ i, values (q i) = (z i).val) ∧ g z = d} := by
  let S := {q : Fin n → Tape | ∀ i, (listed (unpack (q i))).Infinite}
  have ms : MeasurableSet S :=
    mAll fun i => enum_borel.preimage (mUnpack.comp (measurable_pi_apply i))
  let view (q : S) (i : Fin n) : Enum := ⟨_,q.property i⟩
  have mv : Measurable view := .of_eval fun i =>
    (mUnpack.comp ((measurable_pi_apply i).comp measurable_subtype_coe)).subtype_mk
  refine ⟨hc,fun d => ?_⟩
  have e : {q : Fin n → Tape | ∃ z : Tuple n, (∀ i, values (q i) = (z i).val) ∧ g z = d} =
      Subtype.val '' (view ⁻¹' fiber asX g d) := by
    ext q
    constructor
    · rintro ⟨z,hz,h⟩
      have k (i) := (listed_unpack (q i)).trans (hz i)
      exact ⟨⟨q,fun i => (k i).symm ▸ (z i).property.2⟩,
        ⟨z,fun i => Subtype.ext (k i).symm,h⟩,rfl⟩
    · rintro ⟨p,⟨z,hz,h⟩,rfl⟩
      exact ⟨z,fun i => (listed_unpack _).symm.trans
        (congrArg (fun x : X => x.val) (hz i).symm),h⟩
  rw [e]
  exact (MeasurableEmbedding.subtype_coe ms).measurableSet_image' ((hg d).preimage mv)

/-- Finite support columns agree with arbitrary meets on finite positions. -/
def meets (x : Fin n → Set C) : Family n :=
  insert ∅ (range (fun F : Finset C => {i | (↑F : Set C) ⊆ x i}))

theorem meets_eq (x : Fin n → Set C) : meets x = closedShape x := by
  ext s
  constructor
  · rintro (rfl|⟨F,rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨↑F,rfl⟩
  · rintro (rfl|⟨D,rfl⟩)
    · exact .inl rfl
    obtain ⟨F,e⟩ := finite_inter x D
    exact .inr ⟨F,e.symm⟩

theorem shapes (e : Xhat ↪ X) (x : Fin n → Xhat)
    (h : meets (fun i => (e (x i)).val) = meets (fun i => (x i).val)) :
    shape (fun i => e (x i)) = closedShape (fun i => (x i).val) := by
  rw [meets_eq,meets_eq] at h
  exact h

theorem ordinalInput (z w : Fin n ↪ Xhat)
    (h : closedShape (fun i => (z i).val) = closedShape (fun i => (w i).val)) :
    meets (fun i => (z i).val) = meets (fun i => (w i).val) := by
  rw [meets_eq,meets_eq,h]

/-- Recover the literal intersection support from the unary pieces alone.
For an occurring label, the finite set indexing its piece is itself an
admissible input. This identifies the support even for the empty piece. -/
theorem unary (g : Xhat → Xhat) (core : C → Set C)
    (pieces : ∀ s, (g s).val = ⋃ F : Finset C, ⋃ (_ : (F : Set C) ⊆ s.val),
      {w | (∃ x, w ∈ (g x).val) ∧ (F : Set C) = core w})
    (rich : (∃ s t, (g s).val ≠ (g t).val) → ∀ F : Finset C,
      {w | (∃ x, w ∈ (g x).val) ∧ (F : Set C) = core w}.Infinite) :
    UnarySupport g := by
  have occ (s w) : w ∈ (g s).val ↔ ∃ F : Finset C,
      (F : Set C) ⊆ s.val ∧ (∃ x, w ∈ (g x).val) ∧ (F : Set C) = core w := by
    conv_lhs => rw [pieces s]
    simp only [mem_iUnion₂,mem_ofPred_eq]
    exact exists_congr fun _ => ⟨fun ⟨u,v⟩ => ⟨u,v⟩,fun ⟨u,v⟩ => ⟨u,v⟩⟩
  have mode (w) (hw : ∃ s, w ∈ (g s).val) :
      (core w).Finite ∧ ∀ s : Xhat, w ∈ (g s).val ↔ core w ⊆ s.val := by
    obtain ⟨s,hs⟩ := hw
    obtain ⟨F,_,ex,e⟩ := (occ s w).mp hs
    refine ⟨e ▸ F.finite_toSet,fun x => ⟨?_,fun h => (occ x w).mpr ⟨F,e.symm ▸ h,ex,e⟩⟩⟩
    intro h
    obtain ⟨G,sub,_,eq⟩ := (occ x w).mp h
    exact eq ▸ sub
  have eq (w) (h : ∃ s, w ∈ (g s).val) : supportOf g w = core w := by
    obtain ⟨fin,law⟩ := mode w h
    exact Subset.antisymm
      (fun _ hv => hv ⟨_,fin.countable⟩ ((law _).mpr subset_rfl))
      (fun _ hv x hx => (law x).mp hx hv)
  constructor
  · intro w hw
    rw [eq w hw]
    obtain ⟨fin,law⟩ := mode w hw
    refine ⟨fin,fun s t h => ?_⟩
    rw [law,law]
    exact ⟨fun sub r hr => (h r hr).mp (sub hr),fun sub r hr => (h r hr).mpr (sub hr)⟩
  · rintro ⟨s,t,h⟩ F
    apply (rich ⟨s,t,fun e => h (Subtype.ext e)⟩ F).mono
    rintro w ⟨hw,e⟩
    exact ⟨hw,(eq w hw).trans e.symm⟩

end InvariantsUniversality.Universal.SameHost

namespace InvariantsUniversality.Inside
open InvariantsUniversality.Palette InvariantsUniversality.Layer Set
open ZFSet (pair)

variable {M : V} {A I : Type 1} {b : I → V}

def below (x y : Domain M) := x.down.val ⊆ y.down.val

def apart (x y : Domain M) := ¬ below x y ∧ ¬ below y x

/-- A fork and an isolated point in one internal realization. -/
theorem fork (Z : Closed M) (hn : Has M number) :
    ∃ a b c d : Domain M, below a b ∧ a ≠ b ∧ below c b ∧ c ≠ b ∧
      apart a c ∧ apart a d ∧ apart b d := by
  let y (i : Fin 4) := {j : Fin 4 | j = i ∨ i = 1 ∧ (j = 0 ∨ j = 2)}
  have diag (i) : i ∈ y i := Or.inl rfl
  have hi : Function.Injective y := by
    intro i j e
    have l : i ∈ y j := e ▸ diag i
    have r : j ∈ y i := e.symm ▸ diag j
    exact l.elim id fun h => r.elim Eq.symm fun h' => h'.1.trans h.1.symm
  obtain ⟨z,hz,_⟩ := pools Z hn (⟨_,closedShape_good hi⟩ : Color 4)
  have eq : shape (z.trans (out M)) = closedShape y := congrArg Subtype.val hz
  have ok (i j : Fin 4) : below (z i) (z j) ↔ y i ⊆ y j := by
    constructor
    · intro h r hr
      have hcol : column y r ∈ shape (z.trans (out M)) := eq.symm ▸ column_mem y r
      rcases hcol with e|⟨D,e⟩
      · exact (show i ∈ (∅ : Set (Fin 4)) from e ▸ (show i ∈ column y r from hr)).elim
      have he := Set.ext_iff.mp e
      exact (he j).mpr fun x hx => h ((he i).mp hr x hx)
    · intro h r hr
      have hcol : col (z.trans (out M)) r ∈ closedShape y :=
        eq ▸ col_mem_shape (z.trans (out M)) r
      rcases hcol with e|⟨D,e⟩
      · exact (show i ∈ (∅ : Set (Fin 4)) from e ▸ (show i ∈ col (z.trans (out M)) r from hr)).elim
      have he := Set.ext_iff.mp e
      exact (he j).mpr fun x hx => h ((he i).mp hr x hx)
  have neg (i j : Fin 4) (h : i ∉ y j) : ¬ below (z i) (z j) :=
    fun k => h ((ok i j).mp k (diag i))
  refine ⟨z 0,z 1,z 2,z 3,(ok _ _).mpr ?_,z.injective.ne (by decide),
    (ok _ _).mpr ?_,z.injective.ne (by decide),⟨neg _ _ ?_,neg _ _ ?_⟩,
    ⟨neg _ _ ?_,neg _ _ ?_⟩,⟨neg _ _ ?_,neg _ _ ?_⟩⟩
  · intro r h
    exact .inr ⟨rfl,.inl (h.resolve_right fun e => zero_ne_one e.1)⟩
  · intro r h
    exact .inr ⟨rfl,.inr (h.resolve_right fun e => (by decide : (2 : Fin 4) ≠ 1) e.1)⟩
  all_goals simp [y]

def two (x y : Domain M) (h : x ≠ y) : Fin 2 ↪ Domain M where
  toFun i := if i = 0 then x else y
  inj' := by
    change ∀ i j : Fin 2, (if i = 0 then x else y) = (if j = 0 then x else y) → i = j
    simp [Fin.forall_fin_two,h,h.symm]

/-- There are two undirected pair shapes. Transitivity on the fork forces
one to be identified if the other is identified. -/
theorem alternative (Z : Closed M) (hn : Has M number) (R : Domain M → Domain M → Prop)
    (er : Equivalence R) (same : ∀ z w : Fin 2 ↪ Domain M, shade z = shade w →
      (R (z 0) (z 1) ↔ R (w 0) (w 1))) :
    (∀ x y, R x y) ∨ (∀ x y, R x y → x = y) := by
  obtain ⟨a,b,c,d,ab,ne,cb,nc,ac,ad,bd⟩ := fork Z hn
  have strict {x y : Domain M} (h : below x y) (e : x ≠ y) : ¬ below y x :=
    fun l => e (ULift.ext (Subtype.ext (Subset.antisymm h l)))
  have apart_ne {x y : Domain M} (h : apart x y) : x ≠ y :=
    fun e => h.1 (e ▸ (show below x x from subset_rfl))
  have transfer {x y u v : Domain M} (n : x ≠ y) (m : u ≠ v)
      (l : below x y ↔ below u v) (r : below y x ↔ below v u) : R x y ↔ R u v := by
    have e : shade (two x y n) = shade (two u v m) := by
      apply Subtype.ext
      apply (pair_shape_eq ((two x y n).trans (out M)) ((two u v m).trans (out M))).mpr
      exact ⟨l,r⟩
    exact same _ _ e
  have comp {x y : Domain M} (h : below x y) (n : x ≠ y) : R x y ↔ R a b :=
    transfer n ne (iff_of_true h ab) (iff_of_false (strict h n) (strict ab ne))
  have inc {x y : Domain M} (h : apart x y) : R x y ↔ R a c :=
    transfer (apart_ne h) (apart_ne ac) (iff_of_false h.1 ac.1) (iff_of_false h.2 ac.2)
  have both : R a b ↔ R a c :=
    ⟨fun h => er.trans h (er.symm ((comp cb nc).mpr h)),
     fun h => er.trans ((inc ad).mpr h) (er.symm ((inc bd).mpr h))⟩
  have law (x y) (e : x ≠ y) : R x y ↔ R a b := by
    by_cases l : below x y
    · exact comp l e
    by_cases r : below y x
    · exact (show R x y ↔ R y x from ⟨er.symm,er.symm⟩).trans (comp r e.symm)
    exact (inc ⟨l,r⟩).trans both.symm
  by_cases h : R a b
  · left
    intro x y
    by_cases e : x = y
    · exact e ▸ er.refl x
    exact (law x y e).mpr h
  exact .inr fun x y he => Classical.byContradiction fun ne' => h ((law x y ne').mp he)

open scoped Classical in
def truth (p : Prop) : V := if p then num 1 else num 0

theorem truth_true (p : Prop) : ∅ ∈ truth p ↔ p := by
  by_cases h : p <;> simp [truth,h,num]

theorem truth_ord (p : Prop) : downSet (truth p) ∧ ∀ u ∈ truth p, downSet u := by
  have empty : downSet ∅ := fun h => (ZFSet.notMem_empty _ h).elim
  by_cases h : p
  · rw [truth,ite_eq_left h]
    change downSet ({∅} : V) ∧ ∀ u ∈ ({∅} : V), downSet u
    constructor
    · intro x y hx hy
      rw [ZFSet.mem_singleton.mp hx] at hy
      exact (ZFSet.notMem_empty _ hy).elim
    · intro u hu
      exact (ZFSet.mem_singleton.mp hu).symm ▸ empty
  · rw [truth,ite_eq_right h]
    exact ⟨empty,fun _ hx => (ZFSet.notMem_empty _ hx).elim⟩

theorem truth_expr (Z : Closed M) {c : A → V} (hc : Has M c)
    (ic : Function.Injective c) {p : A → Prop} (h : D M c p) :
    E M c (fun x => truth (p x)) := by
  have one : Has M (fun _ : ULift.{1} Unit => (∅ : V)) :=
    ⟨_,Z.insert Z.zero Z.zero,fun v => by
      change v ∈ ({∅} : V) ↔ _
      rw [ZFSet.mem_singleton]
      exact ⟨fun e => ⟨⟨()⟩,e.symm⟩, fun ⟨_,e⟩ => e.symm⟩⟩
  obtain ⟨s,hs,k,_⟩ := sep_exact Z hc ic h
  have form : D M (times c (fun _ : ULift.{1} Unit => (∅ : V))) (fun a => p a.1) := by
    have e := E.left (M := M) c (fun _ : ULift.{1} Unit => (∅ : V))
    exact (D.mem e (.const hs)).congr fun a => k a.1
  refine E.collect one (E.right _ _) form fun a v => ?_
  by_cases hp : p a <;> simp [truth,hp,num,eq_comm]

theorem points_expr (Z : Closed M) (hn : Has M number) {c : A → V} (hc : Has M c)
    {n : ℕ} {z : I → Fin n ↪ A} (e : E M b (fun i => tuple c (z i))) :
    E M b (fun i => points c (z i)) := by
  let d := times number c
  have v := E.right (M := M) b d
  have u (i : Fin n) : E M b (fun a => c (z a i)) :=
    vec_entry (z := fun a => z a) e i
  have form : D M (times b d)
      (fun a => ∃ i : Fin n, pair (num i.val) (c (z a.1 i)) = d a.2) := by
    simp only [← not_forall_not]
    exact D.neg (D.fin fun i => (D.eq
      ((E.const (Z.num_mem i.val)).mk ((u i).lift d)) v).neg)
  refine E.collect (Has.prod Z hn hc) v form fun a w => ?_
  rw [points,ZFSet.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(⟨i.val⟩,z a i),⟨i,rfl⟩,rfl⟩
  · rintro ⟨x,⟨i,e'⟩,rfl⟩
    exact ⟨i,e'⟩

theorem truth_data (Z : Closed M) (hn : Has M number) (hd : Has M (base M))
    (ho : Ordered M b) (r : I → Domain M → Domain M → Prop)
    (hr : ∃ s ∈ M, ∀ i x y, pair (b i) (pair (base M x) (base M y)) ∈ s ↔ r i x y) :
    Has M (familyCode (k := fun _ => 2) b (base M)
      (fun i z => truth (r i (z 0) (z 1)))) := by
  obtain ⟨s,hs,h⟩ := hr
  let t := tuple (base M) (n := 2)
  let d := times b t
  have ht : Has M d := Has.prod Z ho.1 (tuple_has Z hd (base_inj M) 2)
  have inj : Function.Injective d := by
    intro x y e
    obtain ⟨m,n⟩ := ZFSet.pair_injective e
    exact Prod.ext (ho.2.1 m) (tuple_inj (base_inj M) n)
  have i := E.left (M := M) b t
  have z := E.right (M := M) b t
  have entry (k : Fin 2) : E M d (fun p => base M (p.2 k)) :=
    vec_entry (c := base M) (z := fun p : I × (Fin 2 ↪ Domain M) => p.2) z k
  have form := (D.mem (i.mk ((entry 0).mk (entry 1))) (.const hs)).congr
    (q := fun p => r p.1 (p.2 0) (p.2 1)) fun p => h _ _ _
  have pts := points_expr Z hn hd (z := Prod.snd (α := I) (β := Fin 2 ↪ Domain M)) z
  obtain ⟨a,ha,e⟩ := Z.image ht (i.mk (pts.mk (truth_expr Z ht inj form)))
  exact ⟨a,ha,fun v => (e v).trans
    ⟨fun ⟨⟨j,w⟩,eq⟩ => ⟨⟨j,w⟩,eq⟩,fun ⟨⟨j,w⟩,eq⟩ => ⟨(j,w),eq⟩⟩⟩

/-- Feed all equality indicators, together with the constant empty list,
to the same internal ordinal/list input already used for the second pass. -/
theorem unary_of_simultaneous (Z : Closed M) (hn : Has M number) (hd : Has M (base M))
    (one : Simultaneous M) : Unary M := by
  intro J q order r er h
  let t : Tests M q (base M) := ⟨fun _ => 2,fun _ => by decide,
    E.graph Z order.1 (.const (Z.num_mem 2)),
    fun i z => truth (r i (z 0) (z 1)),fun _ _ => truth_ord _,
    truth_data Z hn hd order r h⟩
  have empty : Listed M ∅ := by
    simpa using digit_list Z hn (D.const number False)
  obtain ⟨e,he,_,stable⟩ := one order t (fun _ => ∅)
    (E.graph Z hd (.const empty.1)) (fun _ => empty)
  refine ⟨e,he,fun i => alternative Z hn (fun x y => r i (e x) (e y))
    ⟨fun _ => (er i).refl _,fun u => (er i).symm u,fun u v => (er i).trans u v⟩ ?_⟩
  intro z w eq
  have k : truth (r i (e (z 0)) (e (z 1))) = truth (r i (e (w 0)) (e (w 1))) :=
    stable i z w eq
  exact (truth_true _).symm.trans ((iff_of_eq (congrArg (fun v : V => ∅ ∈ v) k)).trans
    (truth_true _))

/-- The internal host consumer needs only the one earlier simultaneous
input. Its two uses quantify over actual graphs belonging to the same M. -/
theorem same_model (Z : Closed M) (hn : Has M number) (one : Simultaneous M)
    {c f : A → V} (hc : Has M c) (ic : Function.Injective c) (hf : Graph M c f)
    (fi : Function.Injective f) (hh : ∀ a, HC M (f a))
    (j₀ : Domain M ↪ A) (hj₀ : Graph M (base M) (c ∘ j₀)) :
    ∃ t, Tables M t ∧ (∀ a, f a ∈ t) ∧
      (∀ n, 0 < n → let r := colorAt (n := n) t f
        Graph M (tuple c) (paint ∘ r) ∧ Function.Surjective r ∧
        Graph M (entries c) (orbitCode ∘ Universal.descend r) ∧
        Function.Surjective (Universal.descend r) ∧
        ∀ σ z, r (Universal.reindex σ z) = σ • r z) ∧
      ∀ j : Domain M ↪ A, Graph M (base M) (c ∘ j) →
        Covers t f j ∧
        ∀ {J : Type 1} {q : J → V}, Ordered M q → ∀ p : Tests M q c,
          ∃ l : Domain M ↪ A, Graph M (base M) (c ∘ l) ∧ range l ⊆ range j ∧
            (∀ n (z : Fin n ↪ Domain M), colorAt t f (z.trans l) = shade z) ∧
            Covers t f l ∧ Answers M t f l p := by
  have hd : Has M (base M) := Z.image hj₀ (.fst (g := c ∘ j₀) (.arg _))
  have unary : Unary M := unary_of_simultaneous Z hn hd one
  obtain ⟨t,T,ht,read,pass⟩ := internal_transfer Z hn unary one hc ic hf fi hh
  obtain ⟨s,_,hs,all,onto⟩ := internal_onto Z hn unary one hc ic hf fi hh j₀ hj₀
  have eq (n : ℕ) : colorAt (n := n) t f = colorAt s f := funext (colorAt_bound ht hs)
  refine ⟨t,T,ht,fun n h => ?_,fun j hj => ⟨?_,fun {J q} order p => ?_⟩⟩
  · refine ⟨(read n).1,?_,(read n).2.1,?_,(read n).2.2⟩
    · rw [eq]
      exact (onto n h).2.1
    · rw [eq]
      exact (onto n h).2.2.2
  · intro n hn'
    rw [eq]
    exact all j hj n hn'
  · obtain ⟨a,e,_,_,_,_,hl,_,_,_,_,same,_,hit,ans⟩ := pass j hj order p
    exact ⟨e.trans (a.trans j),hl,range_comp_subset_range (e.trans a) j,
      fun n z => (same n z).2.2,hit,ans⟩

end InvariantsUniversality.Inside
