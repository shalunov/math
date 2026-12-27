module

public import IU331Inside

/-! §3.3.1. Simultaneous transfer on internal sets and reflection on representatives. -/

@[expose] public section
noncomputable section

namespace InvariantsUniversality.Inside
open InvariantsUniversality.Layer InvariantsUniversality.Palette Set
open ZFSet (pair)

variable {M t : V} {A B I : Type 1} {c : A → V} {d : B → V} {n : ℕ}

theorem offset (hn : Has M number) (m : ℕ) :
    E M number (fun k => num (k.down + m)) := by
  induction m with
  | zero => exact .arg _
  | succ m ih =>
    have x := E.right (M := M) number number
    have y := ih.lift number
    refine E.collect hn x ((D.eq x y).or (.mem x y)) fun k z => ?_
    rw [← Nat.add_assoc, num, ZFSet.mem_insert_iff]
    have sub (i : ℕ) : ∀ v ∈ num i, ∃ j, number j = v := by
      induction i with
      | zero => exact fun v h => (ZFSet.notMem_empty v h).elim
      | succ i hi =>
        intro v h
        rcases ZFSet.mem_insert_iff.mp h with h|h
        · exact ⟨⟨i⟩,h.symm⟩
        · exact hi v h
    constructor
    · rintro (rfl|h)
      · exact ⟨⟨k.down+m⟩,.inl rfl,rfl⟩
      obtain ⟨j,rfl⟩ := sub _ _ h
      exact ⟨j,.inr h,rfl⟩
    · rintro ⟨j,h,rfl⟩
      exact h

/-- Arithmetic progressions are internal even when an arbitrary external
enumeration of countably many reals would fail to be internal. -/
theorem residue (Z : Closed M) (hn : Has M number) {m : ℕ} (a : Fin m) :
    D M number (fun k => k.down % m = a.val) := by
  let P (s : V) (k : N) := k.down = a.val ∨
    ∃ j : N, k.down = j.down + m ∧ number j ∈ s
  have form : ∀ {J : Type 1} {b g : J → V} (u : J → N),
      E M b g → E M b (number ∘ u) → D M b (fun i => P (g i) (u i)) := by
    intro J b g u h v
    have w := E.right (M := M) b number
    have l := (offset hn m).sub (i := Prod.snd) w
    refine ((D.eq v (.const (Z.num_mem a.val))).congr (fun _ => num_inj.eq_iff)).or ?_
    exact D.ex hn (((D.eq (v.lift _) l).congr (fun _ => num_inj.eq_iff)).and
      (.mem w (h.lift _)))
  obtain ⟨s,hs,k⟩ := fixed Z hn number_inj P
    (fun sub _ => Or.imp_right fun ⟨j,e,h⟩ => ⟨j,e,sub h⟩) form
  refine (D.mem (.arg _) (.const hs)).congr ?_
  rintro ⟨i⟩
  change num i ∈ s ↔ i % m = a.val
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have ha := a.isLt
    refine (k ⟨i⟩).trans ?_
    constructor
    · rintro (e|⟨j,e,h⟩)
      · change i = a.val at e
        exact (Nat.mod_eq_of_lt (e.symm ▸ ha)).trans e
      change i = j.down + m at e
      rw [e, Nat.add_mod_right]
      exact (ih j.down (by omega)).mp h
    · intro h
      by_cases l : i < m
      · exact .inl ((Nat.mod_eq_of_lt l).symm.trans h)
      have e : i = i - m + m := by omega
      refine .inr ⟨⟨i-m⟩,e,(ih (i-m) (by omega)).mpr ?_⟩
      exact (Nat.add_mod_right (i-m) m).symm.trans (congrArg (· % m) e.symm |>.trans h)

def digit (k : N) := word number (number k)

theorem digit_inj : Function.Injective digit := by
  have sub (i : ℕ) : num i ∈ supported (range number) := by
    induction i with
    | zero => exact fun b h => (ZFSet.notMem_empty b h).elim
    | succ i ih =>
      intro b h
      rcases ZFSet.mem_insert_iff.mp h with e|e
      · exact ⟨⟨i⟩,e.symm⟩
      · exact ih b e
  exact fun i j e => number_inj (word_inj (Subset.refl (range number)) (sub i.down) (sub j.down) e)

theorem digit_list (Z : Closed M) (hn : Has M number) {p : N → Prop} (hp : D M number p) :
    Listed M {r | ∃ k, p k ∧ digit k = r} := by
  have u := E.arg (M := M) number
  have w := word_expr hn (u.graph Z hn) u
  obtain ⟨s,hs,e⟩ := filtered Z hn w hp
  refine ⟨?_,p,digit,?_,fun _ => Iff.rfl⟩
  · suffices s = pack real {r | ∃ k, p k ∧ digit k = r} from this ▸ hs
    apply ZFSet.ext
    intro v
    rw [e,pack,ZFSet.mem_range]
    exact ⟨fun ⟨k,h,g⟩ => ⟨⟨_,k,h,rfl⟩,g⟩,by rintro ⟨⟨_,k,h,rfl⟩,g⟩; exact ⟨k,h,g⟩⟩
  · obtain ⟨b,hb,k⟩ := filtered Z hn (u.mk w) hp
    exact ⟨b,hb,fun v => (k v).trans ⟨fun ⟨i,h,g⟩ => ⟨⟨i,h⟩,g⟩,
      fun ⟨i,g⟩ => ⟨_,i.property,g⟩⟩⟩

theorem Listed.count {s : Set C} (h : Listed M s) : s.Countable := by
  obtain ⟨_,p,r,_,k⟩ := h
  exact (countable_range r).mono fun a ha => by
    obtain ⟨i,_,hi⟩ := (k a).mp ha
    exact ⟨i,hi⟩

def out (M : V) : Domain M ↪ X where
  toFun x := ⟨_,x.down.property.1.count,x.down.property.2⟩
  inj' _ _ e := ULift.ext (Subtype.ext (congrArg (fun x : X => x.val) e))

def shade (z : Fin n ↪ Domain M) := color (z.trans (out M))

/-- Reindex the original incidence pools by residue classes. Every nonzero
column has infinitely many internal witnesses. No external tag graph enters M. -/
theorem pools (Z : Closed M) (hn : Has M number) (a : Color n) :
    ∃ z : Fin n ↪ Domain M, shade z = a ∧
      ∀ s ∈ a.val, {r | col (z.trans (out M)) r = s ∧ real r ∈ M}.Infinite := by
  classical
  obtain ⟨m,⟨b⟩⟩ := Finite.exists_equiv_fin (Set (Fin n))
  have hm : 0 < m := (b ∅).pos
  let part (k : N) := b.symm ⟨k.down % m,Nat.mod_lt _ hm⟩
  let sends (s : Set (Fin n)) (j : ℕ) : N := ⟨(b s).val + m*j⟩
  have ep (s j) : part (sends s j) = s := by
    apply b.injective
    unfold part
    rw [b.apply_symm_apply]
    exact Fin.ext ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (b s).isLt))
  let p (i : Fin n) (k : N) := part k ∈ a.val ∧ i ∈ part k
  have hp (i) : D M number (p i) := by
    have e (s : Set (Fin n)) : D M number (fun k => part k = s) :=
      (residue Z hn (b s)).congr fun k => by
        rw [← b.injective.eq_iff (a := part k)]
        unfold part
        rw [b.apply_symm_apply,Fin.ext_iff]
    exact (D.fin (r := fun k s => part k = s → s ∈ a.val ∧ i ∈ s)
      fun s => (e s).imp (.const _ _)).congr fun k =>
        ⟨fun h => h _ rfl,fun h s eq => eq ▸ h⟩
  let y (i : Fin n) := {r | ∃ k, p i k ∧ digit k = r}
  have inj (s) : Function.Injective (digit ∘ sends s) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel
      (congrArg ULift.down (digit_inj h)))
  have colEq (s) (hs : s ∈ a.val) (j) : column y (digit (sends s j)) = s := by
    ext i
    exact ⟨fun ⟨k,h,e⟩ => ep s j ▸ (digit_inj e ▸ h : p i (sends s j)).2,
      fun h => ⟨_,by simp only [p,ep,hs,h,and_self],rfl⟩⟩
  let x (i) : Domain M := ⟨⟨y i,digit_list Z hn (hp i),
    (infinite_range_of_injective (inj univ)).mono (by
      rintro _ ⟨j,rfl⟩
      exact (Set.ext_iff.mp (colEq univ a.property.2.1 j) i).mpr (mem_univ i))⟩⟩
  have pi (i j) (h : x i = x j) : i = j := by
    apply a.property.2.2.2
    intro s hs
    rw [← colEq s hs 0]
    change _ ∈ (x i).down.val ↔ _ ∈ (x j).down.val
    rw [h]
  let z : Fin n ↪ Domain M := ⟨x,fun {i j} => pi i j⟩
  have many (s) (hs : s ∈ a.val) :
      {r | col (z.trans (out M)) r = s ∧ real r ∈ M}.Infinite := by
    apply (infinite_range_of_injective (inj s)).mono
    rintro _ ⟨j,rfl⟩
    have e := E.arg (M := M) number
    exact ⟨colEq s hs j, Has.mem Z (Z.image hn (word_expr hn (e.graph Z hn) e)) _⟩
  have raw : range (col (z.trans (out M))) = range (col (realize a)) := by
    rw [occurrences]
    refine Subset.antisymm (range_subset_iff.mpr ?_) ?_
    · intro r
      change column y r ∈ a.val
      rcases (column y r).eq_empty_or_nonempty with h|⟨i,k,⟨hs,_⟩,rfl⟩
      · exact h.symm ▸ a.property.1
      have e : column y (digit k) = part k := by
        ext l
        exact ⟨fun ⟨j,h,g⟩ => (digit_inj g ▸ h : p l k).2,fun h => ⟨k,⟨hs,h⟩,rfl⟩⟩
      exact e.symm ▸ hs
    · intro s hs
      obtain ⟨r,hr,_⟩ := (many s hs).nonempty
      exact ⟨r,hr⟩
  refine ⟨z,Subtype.ext ?_,many⟩
  rw [occurrences] at raw
  refine Subset.antisymm (a.property.contains_shape _ fun r => raw ▸ mem_range_self r) ?_
  exact raw ▸ (range_subset_iff.mpr (col_mem_shape (z.trans (out M))))

/-- The top layer is a singleton for the pure invariant itself. -/
theorem top (y : V) :
    IsGreatest {ξ | (layer y ξ).Nonempty} y.rank ∧ layer y y.rank = {y} := by
  refine ⟨⟨by simp [layer_top],?_⟩,layer_top y⟩
  rintro ξ ⟨u,h⟩
  exact le_of_not_gt fun l => by
    rw [layer_above l] at h
    exact h

/-- The one roster restricts internally to exactly the common earlier layers.
Outside its domain every characteristic word is zero. -/
def Pool (M : V) (f : A → V) (ξ : Ordinal.{0}) (u : N → V) :=
  ∃ s ∈ M, (∀ a, (s : Set V) = ⋃ η < ξ, layer (f a) η) ∧
    Has M (fun k : {k // u k ∈ s} => pair (number k.val) (u k.val)) ∧
    (∀ v, v ∈ s ↔ ∃ k, u k ∈ s ∧ u k = v) ∧
    ∀ a, ∀ v ∈ layer (f a) ξ, v ∈ supported (s : Set V) ∧
      ∀ k : N, u k ∉ s → word u v k.down = false

theorem pool_exact (Z : Closed M) (T : Tables M t) (hn : Has M number)
    {f : A → V} (ht : ∀ a, f a ∈ t) {ξ : Iio t.rank} {u : N → V}
    (low : ∀ η : Iio t.rank, η < ξ → ∀ a b, layer (f a) η = layer (f b) η)
    (hu : Graph M number u) (roster : ∃ a, range u = tc (f a)) :
    Pool M f ξ.val u := by
  obtain ⟨a,ha⟩ := roster
  have e := E.ofGraph hu number_inj
  have l := (rank_order Z T).1.mem Z ξ
  have h := D.mem e (.const l)
  obtain ⟨s,hs,k⟩ := filtered Z hn e h
  have eq (i) : (s : Set V) = ⋃ η < ξ.val, layer (f i) η := by
    have he : (⋃ η < ξ.val, layer (f i) η) = ⋃ η < ξ.val, layer (f a) η :=
      iUnion₂_congr fun η hη => low ⟨η,hη.trans ξ.property⟩ hη i a
    rw [he]
    ext v
    change v ∈ s ↔ _
    rw [k,mem_iUnion₂]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨_,(ZFSet.mem_sep.mp hj).2,ha ▸ mem_range_self j,rfl⟩
    · rintro ⟨η,hη,hv,e'⟩
      obtain ⟨j,rfl⟩ := (ha.symm ▸ hv : v ∈ range u)
      exact ⟨j,ZFSet.mem_sep.mpr ⟨T.contains (ht a) hv,e'.trans_lt hη⟩,rfl⟩
  obtain ⟨b,hb,hg⟩ := filtered Z hn ((E.arg _).mk e) (.mem e (.const hs))
  refine ⟨s,hs,eq,⟨b,hb,fun v => (hg v).trans
    ⟨fun ⟨i,q,r⟩ => ⟨⟨i,q⟩,r⟩,fun ⟨i,r⟩ => ⟨_,i.property,r⟩⟩⟩,?_,?_⟩
  · intro v
    exact ⟨fun hv => by
      obtain ⟨i,_,rfl⟩ := (k v).mp hv
      exact ⟨i,hv,rfl⟩,by rintro ⟨_,h',rfl⟩; exact h'⟩
  · intro i v hv
    have sub : v ∈ supported (s : Set V) := by
      intro b h'
      rw [eq i]
      exact mem_iUnion₂.mpr ⟨_,(ZFSet.rank_lt_of_mem h').trans_eq hv.2,
        Relation.ReflTransGen.tail hv.1 h',rfl⟩
    refine ⟨sub,fun k' hk => ?_⟩
    have ne : u k' ∉ v := fun h' => hk (sub _ h')
    simpa [word] using ne

/-- A well-order on the actual set of codes. -/
def Ordered (M : V) (b : I → V) :=
  Has M b ∧ Function.Injective b ∧ ∃ r ∈ M, IsWellOrder I (fun i j => pair (b i) (b j) ∈ r)

/-- One internal family across all arities. Use the ordinary graphs of the
finite tuples here so pullback works uniformly in a variable arity. -/
def points (c : A → V) (z : Fin n ↪ A) :=
  ZFSet.range fun j => pair (num j.val) (c (z j))

def familyCode {k : I → ℕ} (b : I → V) (c : A → V)
    (g : ∀ i, (Fin (k i) ↪ A) → V) (p : Σ i, Fin (k i) ↪ A) :=
  pair (b p.1) (pair (points c p.2) (g p.1 p.2))

structure Tests (M : V) (b : I → V) (c : A → V) where
  k : I → ℕ
  pos : ∀ i, 0 < k i
  arity : Graph M b (fun i => num (k i))
  g : ∀ i, (Fin (k i) ↪ A) → V
  ordinal : ∀ i z, downSet (g i z) ∧ ∀ u ∈ g i z, downSet u
  data : Has M (familyCode b c g)

variable {b : I → V}

theorem pull_data [Small.{0} B] (Z : Closed M) (hn : Has M number) (hd : Has M d) (ha : Has M c) (hc : Function.Injective c)
    (hd' : Function.Injective d) (j : B ↪ A) (hj : Graph M d (c ∘ j)) (p : Tests M b c) :
    Has M (familyCode (k := p.k) b d (fun i z => p.g i (z.trans j))) := by
  let W := Σ i, Fin (p.k i) ↪ A
  let v := familyCode b c p.g
  let a (x : W) := points c x.2
  let u (x : W) := p.g x.1 x.2
  let keyOf (x : W) := b x.1
  have k : E M v keyOf := E.fst (g := fun x => pair (a x) (u x)) (.arg _)
  have r := E.snd (M := M) (c := v) (f := keyOf)
    (g := fun x => pair (a x) (u x)) (.arg _)
  have l := E.fst (f := a) (g := u) r
  have e := E.snd (f := a) (g := u) r
  let h := times number d
  have hh := Has.prod Z hn hd
  have i := E.left (M := M) number d
  have y := (E.ofGraph hj hd').sub (i := Prod.snd) (E.right number d)
  have q := (i.mk y).sub (i := Prod.snd (α := W)) (E.right v h)
  let good (x : W) := ∀ m : N, (∃ z : A, pair (number m) (c z) ∈ a x) →
    ∃ w : B, pair (number m) (c (j w)) ∈ a x
  let undo (x : W) := ZFSet.range fun z : {z : N × B // pair (number z.1) (c (j z.2)) ∈ a x} =>
    h z.val
  have inv : E M v undo := by
    refine E.collect hh (E.right _ h) (.mem q (l.lift _)) fun x z => ?_
    unfold undo
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨t',ht'⟩ => ⟨_,t'.property,ht'⟩,fun ⟨w,hw,he⟩ => ⟨⟨w,hw⟩,he⟩⟩
  have dom : D M v good := by
    have n' := E.right (M := M) v number
    have z := E.right (M := M) (times v number) c
    refine D.all (.inl hn) (D.imp (D.ex ha
      (.mem ((n'.lift _).mk z) ((l.lift _).lift _))) (D.ex hd
      (.mem ((n'.lift _).mk ((E.ofGraph hj hd').sub (i := Prod.snd) (E.right _ d)))
        ((l.lift _).lift _))))
  obtain ⟨s,hs,hs'⟩ := filtered Z p.data (k.mk (inv.mk e)) dom
  have iff (i) (z : Fin (p.k i) ↪ B) :
      good ⟨i,z.trans j⟩ ∧ undo ⟨i,z.trans j⟩ = points d z := by
    constructor
    · rintro m ⟨w,hw⟩
      obtain ⟨l',hl⟩ := ZFSet.mem_range.mp hw
      exact ⟨z l',ZFSet.mem_range.mpr ⟨l',by rw [(ZFSet.pair_injective hl).1]; rfl⟩⟩
    · apply ZFSet.ext
      intro t'
      unfold undo points
      rw [ZFSet.mem_range,ZFSet.mem_range]
      constructor
      · rintro ⟨⟨⟨m,w⟩,hm⟩,rfl⟩
        obtain ⟨l',hl⟩ := ZFSet.mem_range.mp hm
        obtain ⟨h1,h2⟩ := ZFSet.pair_injective hl
        exact ⟨l',congrArg₂ pair h1 (congrArg d (j.injective (hc h2)))⟩
      · rintro ⟨m,rfl⟩
        exact ⟨⟨(⟨m.val⟩,z m),ZFSet.mem_range.mpr ⟨m,rfl⟩⟩,rfl⟩
  refine ⟨s,hs,fun q' => (hs' q').trans ?_⟩
  constructor
  · rintro ⟨⟨i,z⟩,hz,rfl⟩
    have cover (m) : ∃ w, j w = z m := by
      obtain ⟨w,hw⟩ := hz ⟨m.val⟩ ⟨z m,ZFSet.mem_range.mpr ⟨m,rfl⟩⟩
      obtain ⟨l',hl⟩ := ZFSet.mem_range.mp hw
      obtain ⟨h1,h2⟩ := ZFSet.pair_injective hl
      exact ⟨w,(hc h2).symm.trans (congrArg z (Fin.ext (num_inj h1)))⟩
    choose w hw using cover
    let y' : Fin (p.k i) ↪ B := ⟨w,fun x y hxy =>
      z.injective ((hw x).symm.trans ((congrArg j hxy).trans (hw y)))⟩
    have he : z = y'.trans j := Function.Embedding.ext fun m => (hw m).symm
    refine ⟨⟨i,y'⟩,?_⟩
    rw [he]
    exact congrArg (fun t' => pair (b i) (pair t' (p.g i (y'.trans j)))) (iff i y').2.symm
  · rintro ⟨⟨i,z⟩,rfl⟩
    exact ⟨⟨i,z.trans j⟩,(iff i z).1,
      congrArg (fun t' => pair (b i) (pair t' (p.g i (z.trans j)))) (iff i z).2⟩

/-- Host-free restrictions of the two independent upstream statements. -/
def Unary (M : V) := ∀ {J : Type 1} {q : J → V}, Ordered M q →
  ∀ r : J → Domain M → Domain M → Prop, (∀ i, Equivalence (r i)) →
    (∃ s ∈ M, ∀ i x y, pair (q i) (pair (base M x) (base M y)) ∈ s ↔ r i x y) →
    ∃ e : Domain M ↪ Domain M, Graph M (base M) (base M ∘ e) ∧
      ∀ i, (∀ x y, r i (e x) (e y)) ∨ (∀ x y, r i (e x) (e y) → x = y)

structure FreeRows (M : V) (g : Domain M → Set C) where
  labels : Finset C → Set C
  apart : ∀ {F G}, F ≠ G → Disjoint (labels F) (labels G)
  occurs : ∀ x w, w ∈ g x ↔ ∃ F : Finset C, (F : Set C) ⊆ x.down.val ∧ w ∈ labels F
  rich : (∃ x y, g x ≠ g y) → ∀ F : Finset C, (∀ r ∈ F, real r ∈ M) → (labels F).Nonempty

def Simultaneous (M : V) := ∀ {J : Type 1} {q : J → V}, Ordered M q →
  ∀ (p : Tests M q (base M)) (g : Domain M → Set C), Graph M (base M) (fun x => pack real (g x)) →
    (∀ x, Listed M (g x)) →
    ∃ e : Domain M ↪ Domain M, Graph M (base M) (base M ∘ e) ∧
      Nonempty (FreeRows M (g ∘ e)) ∧
      ∀ i (z w : Fin (p.k i) ↪ Domain M), shade z = shade w →
        p.g i (z.trans e) = p.g i (w.trans e)

theorem FreeRows.exact (Z : Closed M) {g : Domain M → Set C} (h : FreeRows M g)
    (v : ∃ x y, g x ≠ g y) (z : Fin n ↪ Domain M) :
    let x := fun i => g (z i)
    insert ∅ (range (column x)) = (shade z).val ∧ closedShape x = (shade z).val := by
  let x := fun i => g (z i)
  let y := fun i => (z i).down.val
  have colEq {F : Finset C} {w} (hw : w ∈ h.labels F) :
      column x w = {i | (F : Set C) ⊆ y i} := by
    ext i
    change w ∈ g (z i) ↔ _
    rw [h.occurs]
    constructor
    · rintro ⟨G,k,l⟩
      have e : G = F := by
        by_contra ne
        exact disjoint_left.mp (h.apart ne) l hw
      exact e ▸ k
    · exact fun k => ⟨F,k,hw⟩
  have raw : insert ∅ (range (column x)) = (shade z).val := by
    ext s
    constructor
    · rintro (rfl|⟨w,rfl⟩)
      · exact .inl rfl
      rcases (column x w).eq_empty_or_nonempty with e|⟨i,hi⟩
      · exact .inl e
      obtain ⟨F,_,hw⟩ := (h.occurs (z i) w).mp hi
      exact .inr ⟨↑F,colEq hw⟩
    · rintro (rfl|⟨D,rfl⟩)
      · exact .inl rfl
      obtain ⟨F,e⟩ := Universal.finite_inter y D
      change {i | ∀ r ∈ D, i ∈ column y r} ∈ insert ∅ (range (column x))
      rw [e]
      rcases {i | (F : Set C) ⊆ y i}.eq_empty_or_nonempty with he|⟨i,hi⟩
      · exact .inl he
      obtain ⟨w,hw⟩ := h.rich v F fun r hr => Z.down
        (ZFSet.mem_range.mpr ⟨⟨r,hi hr⟩,rfl⟩) (z i).down.property.1.1
      exact .inr ⟨w,colEq hw⟩
  refine ⟨raw,Subset.antisymm ?_ ?_⟩
  · rintro s (rfl|⟨D,rfl⟩)
    · exact .inl rfl
    obtain ⟨F,e⟩ := Universal.finite_inter x D
    rw [e]
    clear e
    classical
    induction F using Finset.induction_on with
    | empty => simpa using (shade z).property.2.1
    | @insert w F _ ih =>
      have hw : column x w ∈ (shade z).val := raw ▸ mem_insert_of_mem _ (mem_range_self w)
      simpa [Set.insert_subset_iff, Set.ofPred_and, column] using
        (shade z).property.2.2.1 _ hw _ ih
  · rw [← raw]
    rintro _ (rfl|⟨w,rfl⟩)
    · exact .inl rfl
    · exact column_mem x w

theorem compGraph {L : Type 1} {e : L → V} {u : L → B} {v : B → A}
    (Z : Closed M) (he : Has M e) (ie : Function.Injective e) (id' : Function.Injective d)
    (hu : Graph M e (d ∘ u)) (hv : Graph M d (c ∘ v)) : Graph M e (c ∘ v ∘ u) :=
  ((E.ofGraph hv id').sub (i := u) (E.ofGraph hu ie)).graph Z he

def Covers (t : V) (f : A → V) (j : Domain M ↪ A) :=
  ∀ n, 0 < n →
    (∀ a : Color n, ∃ z : Fin n ↪ A, range z ⊆ range j ∧ colorAt t f z = a) ∧
    ∀ o : Orbit n, ∃ s : powersetCard A n, (s : Set A) ⊆ range j ∧
      Universal.descend (colorAt t f) s = o

theorem covers {f : A → V} (Z : Closed M) (hn : Has M number)
    {j l : Domain M ↪ A} (sub : range l ⊆ range j)
    (eq : ∀ m (z : Fin m ↪ Domain M), colorAt t f (z.trans l) = shade z) :
    Covers t f j := by
  intro m _
  have hit (a : Color m) : ∃ z : Fin m ↪ A, range z ⊆ range j ∧ colorAt t f z = a := by
    obtain ⟨z,hz,_⟩ := pools Z hn a
    exact ⟨z.trans l,(range_comp_subset_range z l).trans sub,(eq _ z).trans hz⟩
  refine ⟨hit,fun o => ?_⟩
  obtain ⟨a,rfl⟩ := orbit_surjective m o
  obtain ⟨z,hz,rfl⟩ := hit a
  exact ⟨powersetCard.ofFinEmb _ _ z,by rw [powersetCard.coe_ofFinEmb]; exact hz,
    Universal.descend_apply _ (fun σ u => colorAt_perm _ _ u σ) z⟩

def Answers (M t : V) (f : A → V) (j : Domain M ↪ A) (p : Tests M b c) :=
  ∀ i, (∃ F : Color (p.k i) → V, Graph M paint F ∧
    ∀ z : Fin (p.k i) ↪ A, range z ⊆ range j → p.g i z = F (colorAt t f z)) ∧
    ∀ u : powersetCard A (p.k i) → V, (∀ z, u (powersetCard.ofFinEmb _ _ z) = p.g i z) →
      ∃ F : Orbit (p.k i) → V, Graph M orbitCode F ∧
        ∀ s : powersetCard A (p.k i), (s : Set A) ⊆ range j →
          u s = F (Universal.descend (colorAt t f) s)

theorem liftTuple {j : Domain M ↪ A} {z : Fin n ↪ A} (h : range z ⊆ range j) :
    ∃ w : Fin n ↪ Domain M, w.trans j = z := by
  choose w hw using fun i => h (mem_range_self i)
  exact ⟨⟨w,fun a b e => z.injective ((hw a).symm.trans ((congrArg j e).trans (hw b)))⟩,
    Function.Embedding.ext hw⟩

theorem answers (Z : Closed M) (hn : Has M number) {f : A → V}
    (j : Domain M ↪ A) (p : Tests M b c)
    (eq : ∀ m (z : Fin m ↪ Domain M), colorAt t f (z.trans j) = shade z)
    (stable : ∀ i (z w : Fin (p.k i) ↪ Domain M), shade z = shade w →
      p.g i (z.trans j) = p.g i (w.trans j)) : Answers M t f j p := by
  intro i
  have right {a d : V} (h : pair a d ∈ M) : d ∈ M :=
    Z.down (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
      (Z.down (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))) h)
  have mem (z) : p.g i z ∈ M := right (right (Has.mem Z p.data ⟨i,z⟩))
  have pairMem {a d : V} (ha : a ∈ M) (hd : d ∈ M) : pair a d ∈ M :=
    Z.insert (Z.insert ha Z.zero) (Z.insert (Z.insert ha (Z.insert hd Z.zero)) Z.zero)
  choose w hw using fun a : Color (p.k i) => pools Z hn a
  let F (a) := p.g i ((w a).trans j)
  have fact (z : Fin (p.k i) ↪ A) (hz : range z ⊆ range j) :
      p.g i z = F (colorAt t f z) := by
    obtain ⟨x,rfl⟩ := liftTuple hz
    rw [eq]
    exact stable i _ _ (hw _).1.symm
  refine ⟨⟨F,finiteHas Z (fun a => pairMem (paint_mem Z a) (mem ((w a).trans j))),fact⟩,fun u hu => ?_⟩
  have inv : ∀ a b, MulAction.orbitRel (Equiv.Perm (Fin (p.k i))) (Color (p.k i)) a b →
      F a = F b := by
    rintro _ a ⟨σ,rfl⟩
    let z := (w a).trans j
    have e : colorAt t f z = a := (eq _ (w a)).trans (hw a).1
    have h : range (Universal.reindex σ z) = range z := σ.symm.surjective.range_comp z
    have r : range z ⊆ range j := range_comp_subset_range (w a) j
    have k := fact (Universal.reindex σ z) (h.symm ▸ r : range (Universal.reindex σ z) ⊆ range j)
    rw [colorAt_perm,e,← hu] at k
    have a' : powersetCard.ofFinEmb _ _ (Universal.reindex σ z) =
        powersetCard.ofFinEmb _ _ z := by
      apply SetLike.coe_injective
      rw [powersetCard.coe_ofFinEmb,powersetCard.coe_ofFinEmb,h]
    rw [a',hu] at k
    exact k.symm
  let G : Orbit (p.k i) → V := Quotient.lift F inv
  have gm (o : Orbit (p.k i)) : pair (orbitCode o) (G o) ∈ M := by
    obtain ⟨a,rfl⟩ := orbit_surjective _ o
    exact pairMem (pack_mem Z (paint_mem Z) {b | orbit b = orbit a}) (mem ((w a).trans j))
  refine ⟨G,finiteHas Z gm,fun s hs => ?_⟩
  obtain ⟨z,rfl⟩ := powersetCard.ofFinEmb_surjective _ _ s
  rw [powersetCard.coe_ofFinEmb] at hs
  rw [hu,Universal.descend_apply _ (fun σ x => colorAt_perm _ _ x σ)]
  exact fact z hs

/-- Fixed ordered and orbit readers, both stages, the actual common roster,
and the two simultaneous conclusions. The inputs mention no host. -/
theorem internal_transfer (Z : Closed M) (hn : Has M number)
    (first : Unary M) (second : Simultaneous M) (hc : Has M c)
    (ic : Function.Injective c) {f : A → V} (hf : Graph M c f)
    (fi : Function.Injective f) (hh : ∀ a, HC M (f a)) :
    ∃ t, Tables M t ∧ (∀ a, f a ∈ t) ∧
      (∀ m, let r := colorAt (n := m) t f
            Graph M (tuple c) (paint ∘ r) ∧
            Graph M (entries c) (orbitCode ∘ Universal.descend r) ∧
            ∀ σ z, r (Universal.reindex σ z) = σ • r z) ∧
      ∀ j : Domain M ↪ A, Graph M (base M) (c ∘ j) →
      ∀ {J : Type 1} {q : J → V}, Ordered M q → ∀ p : Tests M q c,
      ∃ (a e : Domain M ↪ Domain M) (ξ : Iio t.rank) (u : N → V),
        let k := a.trans j
        let l := e.trans k
        let g := fun x => row u ξ.val (f (k x))
        Graph M (base M) (base M ∘ a) ∧ Graph M (base M) (base M ∘ e) ∧
        Graph M (base M) (c ∘ l) ∧
        IsLeast {η : Iio t.rank | Function.Injective fun x => layer (f (k x)) η} ξ ∧
        Pool M (f ∘ k) ξ.val u ∧ Graph M (base M) (fun x => pack real (g x)) ∧
        Function.Injective g ∧
        (∀ m (z : Fin m ↪ Domain M),
          (2 ≤ m → IsLeast (differing t.rank (f ∘ l ∘ z)) ξ ∧
            Function.Injective (slice (f ∘ l ∘ z) ξ.val)) ∧
          insert ∅ (range (column (g ∘ e ∘ z))) = (shade z).val ∧
          colorAt t f (z.trans l) = shade z) ∧
        Covers t f j ∧ Covers t f l ∧ Answers M t f l p := by
  obtain ⟨t,T,ht,hk,ik,⟨r,hr,er⟩,read,pass⟩ := internal_reader Z hn hc ic hf fi hh
  refine ⟨t,T,ht,read,fun j hj J q hq p => ?_⟩
  obtain ⟨hd,flags',_⟩ := pass j hj
  have order : Ordered M (key t) := by
    refine ⟨hk,ik,r,hr,?_⟩
    rw [show (fun ξ η => pair (key t ξ) (key t η) ∈ r) =
      (fun ξ η => ξ < η) from funext fun ξ => funext fun η => propext (er ξ η)]
    infer_instance
  let rel (ξ : Iio t.rank) (x y : Domain M) := layer (f (j x)) ξ = layer (f (j y)) ξ
  obtain ⟨a,ha,alt⟩ := first order rel
    (fun _ => ⟨fun _ => rfl,fun h => Eq.symm h,fun h k => Eq.trans h k⟩) flags'
  let k := a.trans j
  have hk' : Graph M (base M) (c ∘ k) :=
    compGraph (c := c) (u := a) (v := j) Z hd (base_inj M) (base_inj M) ha hj
  obtain ⟨ξ,u,hξ,low,hu,roster,_,hg,list,inj,eq⟩ :=
    (pass k hk').2.2 fun η => (alt η).imp_right fun h {_ _} he => h _ _ he
  have exactPool := pool_exact Z T hn (fun x => ht (k x)) low hu roster
  let g := fun x => row u ξ.val (f (k x))
  let p' : Tests M q (base M) := ⟨p.k,p.pos,p.arity,fun i z => p.g i (z.trans k),
    fun i z => p.ordinal i (z.trans k),pull_data Z hn hd hc ic (base_inj M) k hk' p⟩
  obtain ⟨e,he,⟨free⟩,stable⟩ := second hq p' g hg list
  let l := e.trans k
  have hl : Graph M (base M) (c ∘ l) :=
    compGraph (c := c) (u := e) (v := k) Z hd (base_inj M) (base_inj M) he hk'
  obtain ⟨z',_,_⟩ := pools Z hn (⟨univ,full_good 2⟩ : Color 2)
  have varies : ∃ x y, (g ∘ e) x ≠ (g ∘ e) y :=
    ⟨z' 0,z' 1,(inj.comp e.injective).ne (z'.injective.ne zero_ne_one)⟩
  have exactRead (m) (z : Fin m ↪ Domain M) : colorAt t f (z.trans l) = shade z :=
    Subtype.ext ((eq m (z.trans e)).trans (free.exact Z varies z).2)
  have sub : range l ⊆ range j := range_comp_subset_range (e.trans a) j
  refine ⟨a,e,ξ,u,ha,he,hl,hξ,exactPool,hg,inj,fun m z =>
    ⟨fun hm => ?_,(free.exact Z varies z).1,exactRead m z⟩,covers Z hn sub exactRead,
    covers Z hn (Subset.refl _) exactRead,answers Z hn l p exactRead stable⟩
  have hi : Function.Injective (slice (f ∘ l ∘ z) ξ.val) :=
    hξ.1.comp (e.injective.comp z.injective)
  refine ⟨⟨?_,?_⟩,hi⟩
  · intro h
    exact Nat.zero_ne_one (congrArg Fin.val (hi (h ⟨0,by omega⟩ ⟨1,by omega⟩)))
  · intro η hη
    exact le_of_not_gt fun lt => hη fun i j => low η lt (e (z i)) (e (z j))

theorem internal_onto (Z : Closed M) (hn : Has M number)
    (first : Unary M) (second : Simultaneous M) (hc : Has M c)
    (ic : Function.Injective c) {f : A → V} (hf : Graph M c f)
    (fi : Function.Injective f) (hh : ∀ a, HC M (f a))
    (j₀ : Domain M ↪ A) (hj₀ : Graph M (base M) (c ∘ j₀)) :
    ∃ t, Tables M t ∧ (∀ a, f a ∈ t) ∧
      (∀ j : Domain M ↪ A, Graph M (base M) (c ∘ j) → Covers t f j) ∧
      ∀ m, 0 < m → let r := colorAt (n := m) t f
        Graph M (tuple c) (paint ∘ r) ∧ Function.Surjective r ∧
        Graph M (entries c) (orbitCode ∘ Universal.descend r) ∧
        Function.Surjective (Universal.descend r) := by
  obtain ⟨t,T,ht,read,pass⟩ := internal_transfer Z hn first second hc ic hf fi hh
  let q : PEmpty.{2} → V := PEmpty.elim
  have nil {L : Type 1} [IsEmpty L] {w : L → V} : Has M w :=
    ⟨∅,Z.zero,fun _ => ⟨fun h => (ZFSet.notMem_empty _ h).elim,
      fun ⟨l,_⟩ => isEmptyElim l⟩⟩
  have ho : Ordered M q := ⟨nil,fun {i} => i.elim,∅,Z.zero,
    { wf := ⟨fun i => i.elim⟩, trichotomous := fun i => i.elim }⟩
  let noTests : Tests M q c := ⟨fun _ => 1,fun _ => Nat.zero_lt_one,nil,
    fun i => i.elim,fun i => i.elim,nil⟩
  have all (j : Domain M ↪ A) (hj : Graph M (base M) (c ∘ j)) : Covers t f j := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hit,_,_⟩ := pass j hj ho noTests
    exact hit
  refine ⟨t,T,ht,all,fun m hm => ⟨(read m).1,?_,(read m).2.1,?_⟩⟩
  · intro a
    obtain ⟨z,_,e⟩ := (all j₀ hj₀ m hm).1 a
    exact ⟨z,e⟩
  · intro o
    obtain ⟨s,_,e⟩ := (all j₀ hj₀ m hm).2 o
    exact ⟨s,e⟩

end InvariantsUniversality.Inside

namespace InvariantsUniversality.Universal
open InvariantsUniversality.Layer InvariantsUniversality.Palette Set MeasureTheory

universe w
variable {R Y : Type*} [MeasurableSpace R] {H : Host R Y} {n : ℕ}

def sat (K : Copy H.π) : Set R := H.π ⁻¹' range K.emb

theorem sat_analytic [TopologicalSpace R] [PolishSpace R] [BorelSpace R]
    (K : Copy H.π) : AnalyticSet (sat (H := H) K) := by
  let : StandardBorelSpace Enum := enum_borel.standardBorel
  let S := {x : R × Enum | H.E.r x.1 (K.lift x.2)}
  have hs : MeasurableSet S := H.eqBorel.preimage
    (measurable_fst.prodMk (K.borel.comp measurable_snd))
  have e : sat (H := H) K = Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨p,rfl⟩ := asX_surjective z
      exact ⟨(x,p),(H.quot _ _).mp (hz.symm.trans (K.comm p).symm),rfl⟩
    · rintro ⟨⟨x,p⟩,hx,rfl⟩
      exact ⟨asX p,(K.comm p).symm.trans ((H.quot _ _).mpr hx).symm⟩
  rw [e]
  exact hs.analyticSet_image measurable_fst

/-- Shrink a Borel upper bound around the saturated copy. Each stage removes
all points equivalent to a point already excluded by the preceding stage. -/
theorem invariant_core (K : Copy H.π) {U : Set R} (hU : MeasurableSet U)
    (sub : sat (H := H) K ⊆ U) :
    ∃ B : Set R, MeasurableSet B ∧ sat (H := H) K ⊆ B ∧ B ⊆ U ∧
      ∀ x y, H.E.r x y → x ∈ B → y ∈ B := by
  let : StandardBorelSpace R := H.standard
  let := upgradeStandardBorel R
  let S := sat (H := H) K
  let P := {B : Set R // MeasurableSet B ∧ S ⊆ B}
  have step (B : P) : ∃ C : P, ∀ x y, H.E.r x y → x ∈ C.val → y ∈ B.val := by
    let bad := {p : R × R | H.E.r p.1 p.2 ∧ p.2 ∉ B.val}
    have hb : MeasurableSet bad := H.eqBorel.inter (B.property.1.compl.preimage measurable_snd)
    have d : Disjoint S (Prod.fst '' bad) := by
      rw [disjoint_left]
      rintro _ hx ⟨⟨x,y⟩,⟨e,h⟩,rfl⟩
      apply h
      apply B.property.2
      exact hx.imp fun _ he => he.trans ((H.quot _ _).mpr e)
    obtain ⟨C,hc,hb',mc⟩ := (sat_analytic (H := H) K).measurablySeparable
      (hb.analyticSet_image measurable_fst) d
    exact ⟨⟨C,mc,hc⟩,fun x y e h => Classical.byContradiction fun hy =>
      disjoint_left.mp hb' ⟨(x,y),⟨e,hy⟩,rfl⟩ h⟩
  choose next hn using step
  let B : ℕ → P := Nat.rec ⟨U,hU,sub⟩ (fun _ => next)
  refine ⟨⋂ i, (B i).val,MeasurableSet.iInter fun i => (B i).property.1,
    subset_iInter fun i => (B i).property.2,iInter_subset (fun i => (B i).val) 0,?_⟩
  exact fun x y e h => mem_iInter.mpr fun i => hn (B i) x y e (mem_iInter.mp h (i+1))

/-- Reflect a single prescribed factor equation one coordinate at a time.
The unreleased coordinates range over the analytic saturation. -/
theorem factor_bound (K : Copy H.π) (p : Test.{_,_,w} H.π) {D : Type} [Finite D]
    (r : (Fin p.n ↪ Y) → D) (hr : ∀ a, MeasurableSet (fiber H.π r a))
    (F : D → Ordinal.{w}) (ok : ∀ z : Fin p.n ↪ Y, range z ⊆ range K.emb → p.eval z = F (r z)) :
    ∃ B : Set R, MeasurableSet B ∧ sat (H := H) K ⊆ B ∧
      ∀ z : Fin p.n ↪ Y, range z ⊆ H.π '' B → p.eval z = F (r z) := by
  classical
  let : StandardBorelSpace R := H.standard
  let := upgradeStandardBorel R
  let S := sat (H := H) K
  let bad := {x | ¬∀ a, x ∈ fiber H.π r a → x ∈ fiber H.π p.eval (F a)}
  have mb : MeasurableSet bad :=
    (mAll (fun a => (hr a).imp (p.borel (F a)))).compl
  let safe (T : Set (Fin p.n)) (B : Set R) :=
    ∀ x : Fin p.n → R, (∀ i, x i ∈ if i ∈ T then B else S) → x ∉ bad
  have step (T : Set (Fin p.n)) (h : T.Finite) :
      ∃ B, MeasurableSet B ∧ S ⊆ B ∧ safe T B := by
    induction T,h using Set.Finite.induction_on with
    | empty =>
      refine ⟨univ,MeasurableSet.univ,subset_univ _,fun x hx hbad => hbad ?_⟩
      rintro a ⟨z,hz,rfl⟩
      refine ⟨z,hz,ok z ?_⟩
      rintro _ ⟨i,rfl⟩
      rw [hz]
      change x i ∈ S
      simpa only [notMem_empty,ite_false] using hx i
    | @insert i T _ _ ih =>
      obtain ⟨B,mB,sub,hs⟩ := ih
      let W : Option (Fin p.n) → Set (Fin p.n → R)
        | none => bad
        | some j => if j = i then univ else (fun x => x j) ⁻¹' (if j ∈ T then B else S)
      have aw : AnalyticSet (⋂ k, W k) := by
        apply AnalyticSet.iInter
        rintro (_|j)
        · exact mb.analyticSet
        · simp only [W]
          split
          · exact MeasurableSet.univ.analyticSet
          refine AnalyticSet.preimage ?_ (continuous_apply j)
          split
          · exact mB.analyticSet
          · exact sat_analytic (H := H) K
      have d : Disjoint S ((fun x : Fin p.n → R => x i) '' ⋂ k, W k) := by
        rw [disjoint_left]
        rintro _ h' ⟨x,hx,rfl⟩
        apply hs x _ (mem_iInter.mp hx none)
        intro j
        by_cases e : j = i
        · subst j
          split
          · exact sub h'
          · exact h'
        · simpa only [W,e,ite_false,mem_preimage] using mem_iInter.mp hx (some j)
      obtain ⟨C,sc,dc,mc⟩ := (sat_analytic (H := H) K).measurablySeparable
        (aw.image_of_continuous (continuous_apply i)) d
      refine ⟨B ∩ C,mB.inter mc,subset_inter sub sc,fun x hx hbad =>
        disjoint_left.mp dc ⟨x,mem_iInter.mpr ?_,rfl⟩ ?_⟩
      · rintro (_|j)
        · exact hbad
        · by_cases e : j = i
          · simp [W,e]
          simp only [W,e,ite_false,mem_preimage]
          have u := hx j
          simp only [mem_insert_iff,e,false_or] at u
          split <;> rename_i h'
          · rw [ite_eq_left h'] at u
            exact u.1
          · rwa [ite_eq_right h'] at u
      · have u := hx i
        rw [ite_eq_left (mem_insert i T)] at u
        exact u.2
  obtain ⟨B,mb',sub,h⟩ := step univ finite_univ
  refine ⟨B,mb',sub,fun z hz => ?_⟩
  choose x hx he using fun i => hz (mem_range_self i)
  have good := h x fun i => by simpa only [mem_univ,ite_true] using hx i
  obtain ⟨y,hy,e⟩ := (not_not.mp good) (r z) ⟨z,fun i => (he i).symm,rfl⟩
  exact (congrArg p.eval (Function.Embedding.ext fun i => (he i).symm.trans (hy i).symm)).trans e

/-- Ordered and unordered prescribed equations on one invariant Borel set,
with the very same witnesses as on the further copy. -/
def Reflected (H : Host R Y) (r : Reader H) (K : Copy H.π) {I D : Type*}
    (p : I → Test.{_,_,w} H.π) (q : D → UTest.{_,_,w} H.π) :=
  ∃ (B : Set R) (F : ∀ i, Color (p i).n → Ordinal.{w}) (G : ∀ i, Orbit (q i).n → Ordinal.{w}),
    MeasurableSet B ∧ sat (H := H) K ⊆ B ∧
    (∀ x y, H.E.r x y → x ∈ B → y ∈ B) ∧
    (∀ i (z : Fin (p i).n ↪ Y), range z ⊆ H.π '' B →
        (p i).eval z = F i (r.read _ z)) ∧
    (∀ i (s : powersetCard Y (q i).n), (s : Set Y) ⊆ H.π '' B →
        (q i).eval s = G i (descend (r.read _) s))

theorem reflect_factors {r : Reader H} {K : Copy H.π} {I D : Type*}
    [Countable I] [Countable D] {p : I → Test.{_,_,w} H.π} {q : D → UTest.{_,_,w} H.π}
    (h : Factors r K p q) : Reflected H r K p q := by
  obtain ⟨F,G,f,g⟩ := h
  choose U mU sU hU using fun i =>
    factor_bound (H := H) K (p i) (r.read _) (r.borel _) (F i) (f i)
  choose W mW sW hW using fun i =>
    factor_bound (H := H) K (q i).ordered
      (fun z => descend (r.read _) (powersetCard.ofFinEmb _ _ z))
      (descend_borel _ (r.perm _) (r.borel _)) (G i)
      (fun (z : Fin (q i).n ↪ Y) hz => g i (powersetCard.ofFinEmb _ _ z)
        (by rw [powersetCard.coe_ofFinEmb]; exact hz))
  obtain ⟨B,mB,sB,bB,inv⟩ := invariant_core (H := H) K
    ((MeasurableSet.iInter mU).inter (MeasurableSet.iInter mW))
    (subset_inter (subset_iInter sU) (subset_iInter sW))
  refine ⟨B,F,G,mB,sB,inv,fun i z hz => hU i z (hz.trans
    (image_mono fun _ hx => mem_iInter.mp (bB hx).1 i)),?_⟩
  intro i s hs
  obtain ⟨z,rfl⟩ := powersetCard.ofFinEmb_surjective _ _ s
  rw [powersetCard.coe_ofFinEmb] at hs
  exact hW i z (hs.trans (image_mono fun _ hx => mem_iInter.mp (bB hx).2 i))

/-- §3.3.1 on Borel representatives, including the final reflected hull.
The ordinary §3.1.1 projection is an explicit upstream requirement. -/
theorem reflected_zfc (H : Host R Y) (one : UnaryProjection) (J₀ : Copy H.π) :
    let r := hcReader H
    (∀ m, 0 < m → Function.Surjective (r.read m) ∧
      Function.Surjective (descend (r.read m)) ∧
      (∀ a, MeasurableSet (fiber H.π (r.read m) a)) ∧
      (∀ o, MeasurableSet (fiber H.π (fun z : Fin m ↪ Y =>
        descend (r.read m) (powersetCard.ofFinEmb m Y z)) o)) ∧
      ∀ σ z, r.read m (reindex σ z) = σ • r.read m z) ∧
    (∀ J : Copy H.π, Realizes r J) ∧
    ∀ (J : Copy H.π) {I D : Type*} [Countable I] [Countable D]
      (p : I → Test.{_,_,w} H.π) (q : D → UTest.{_,_,w} H.π),
      ∃ K : Copy H.π, Further J K ∧ Aligned r K ∧ Realizes r K ∧
        Factors r K p q ∧ Reflected H r K p q := by
  obtain ⟨h,e,a⟩ := hc_zfc.{w} H one J₀
  refine ⟨h,e,fun J I D _ _ p q => ?_⟩
  obtain ⟨K,sub,hk,_,f⟩ := a J p q
  exact ⟨K,sub,hk,e K,f,reflect_factors f⟩

end InvariantsUniversality.Universal
