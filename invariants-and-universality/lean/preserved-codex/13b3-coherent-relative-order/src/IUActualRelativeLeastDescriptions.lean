import IUActualRelativeSyntaxNumbers

/-! Well-ordering the least descriptions on one genuine Def step. -/
noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open FirstOrder FirstOrder.Language Inside
open scoped Ordinal
universe u
attribute [local instance] structureOnX

/-- Strict well-order on a specified domain, without assumptions off it. -/
structure StrictOn {α : Type*} (P : α → Prop) (r : α → α → Prop) : Prop where
  asymm : ∀ {x y}, P x → P y → r x y → ¬ r y x
  total : ∀ {x y}, P x → P y → ¬ r x y → ¬ r y x → x = y
  chain : ∀ {x y z}, P x → P y → P z → r x y → r y z → r x z
  least : ∀ S : α → Prop, (∃ x, P x ∧ S x) → ∃ x, P x ∧ S x ∧ ∀ y, P y → S y → ¬ r y x

namespace StrictOn
variable {α β : Type*} {P : α → Prop} {Q : β → Prop}
  {r : α → α → Prop} {s : β → β → Prop}

theorem pull (h : StrictOn Q s) (L : α → β → Prop)
    (has : ∀ x, P x → ∃ a, Q a ∧ L x a)
    (inj : ∀ {x y a}, P x → P y → L x a → L y a → x = y)
    (cmp : ∀ {x y a b}, P x → P y → L x a → L y b → (r x y ↔ s a b)) :
    StrictOn P r := by
  choose f hf e using has
  constructor
  · intro x y hx hy
    rw [cmp hx hy (e x hx) (e y hy),cmp hy hx (e y hy) (e x hx)]
    exact h.asymm (hf _ hx) (hf _ hy)
  · intro x y hx hy a b
    have t := h.total (hf x hx) (hf y hy) (a ∘ (cmp hx hy (e x hx) (e y hy)).mpr)
      (b ∘ (cmp hy hx (e y hy) (e x hx)).mpr)
    exact inj hx hy (e x hx) (t.symm ▸ e y hy)
  · intro x y z hx hy hz
    rw [cmp hx hy (e x hx) (e y hy),cmp hy hz (e y hy) (e z hz),cmp hx hz (e x hx) (e z hz)]
    exact h.chain (hf _ hx) (hf _ hy) (hf _ hz)
  · rintro S ⟨x,hx,t⟩
    obtain ⟨a,_,⟨z,hz,u,w⟩,l⟩ := h.least (fun a => ∃ z, P z ∧ S z ∧ L z a)
      ⟨_,hf _ hx,x,hx,t,e _ hx⟩
    exact ⟨z,hz,u,fun y hy v g =>
      l _ (hf _ hy) ⟨y,hy,v,e _ hy⟩ ((cmp hy hz (e _ hy) w).mp g)⟩

theorem blocks (h : StrictOn Q s) (L : α → β → Prop)
    (has : ∀ x, P x → ∃ a, Q a ∧ L x a)
    (cross : ∀ {x y a b}, P x → P y → L x a → L y b → s a b → r x y ∧ ¬ r y x)
    (localOrd : ∀ a, Q a → StrictOn (fun x => P x ∧ L x a) r) : StrictOn P r := by
  have cmp {x y a b} (hx : P x) (hy : P y) (ha : Q a) (hb : Q b) (lx : L x a) (ly : L y b)
      (t : r x y) : s a b ∨ a = b := by
    by_cases l : s a b
    · exact .inl l
    exact .inr (h.total ha hb l fun u => (cross hy hx ly lx u).2 t)
  constructor
  · intro x y hx hy t
    obtain ⟨a,ha,lx⟩ := has x hx
    obtain ⟨b,hb,ly⟩ := has y hy
    rcases cmp hx hy ha hb lx ly t with u|rfl
    · exact (cross hx hy lx ly u).2
    exact (localOrd a ha).asymm ⟨hx,lx⟩ ⟨hy,ly⟩ t
  · intro x y hx hy t u
    obtain ⟨a,ha,lx⟩ := has x hx
    obtain ⟨b,hb,ly⟩ := has y hy
    obtain rfl := h.total ha hb (fun w => t (cross hx hy lx ly w).1)
      (fun w => u (cross hy hx ly lx w).1)
    exact (localOrd a ha).total ⟨hx,lx⟩ ⟨hy,ly⟩ t u
  · intro x y z hx hy hz t u
    obtain ⟨a,ha,lx⟩ := has x hx
    obtain ⟨b,hb,ly⟩ := has y hy
    obtain ⟨c,hc,lz⟩ := has z hz
    rcases cmp hx hy ha hb lx ly t with v|rfl <;>
      rcases cmp hy hz hb hc ly lz u with w|rfl
    · exact (cross hx hz lx lz (h.chain ha hb hc v w)).1
    · exact (cross hx hz lx lz v).1
    · exact (cross hx hz lx lz w).1
    · exact (localOrd a ha).chain ⟨hx,lx⟩ ⟨hy,ly⟩ ⟨hz,lz⟩ t u
  · rintro S ⟨x,hx,t⟩
    obtain ⟨a,ha,lx⟩ := has x hx
    obtain ⟨b,hb,⟨y,hy,ly,v⟩,min⟩ := h.least (fun b => ∃ y, P y ∧ L y b ∧ S y)
      ⟨a,ha,x,hx,lx,t⟩
    obtain ⟨z,⟨hz,lz⟩,w,m⟩ := (localOrd b hb).least S ⟨y,⟨hy,ly⟩,v⟩
    refine ⟨z,hz,w,?_⟩
    intro u hu e f
    obtain ⟨c,hc,lu⟩ := has u hu
    rcases cmp hu hz hc hb lu lz f with g|rfl
    · exact min _ hc ⟨u,hu,lu,e⟩ g
    · exact m _ ⟨hu,lu⟩ e f

theorem ord [LinearOrder α] [WellFoundedLT α] (T : α → Prop) : StrictOn T (· < ·) := by
  refine ⟨fun _ _ => lt_asymm,fun _ _ a b => le_antisymm (le_of_not_gt b) (le_of_not_gt a),
    fun _ _ _ => lt_trans,?_⟩
  intro S h
  let U : Set α := {x | T x ∧ S x}
  have e : U.Nonempty := h
  exact ⟨_,(wellFounded_lt.min_mem U e).1,(wellFounded_lt.min_mem U e).2,
    fun y hy t => wellFounded_lt.not_lt_min U (show y ∈ U from ⟨hy,t⟩)⟩

end StrictOn

abbrev OnSet (d : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop) :=
  StrictOn (fun x => x ∈ d) r

def earlier (R x y : ZFSet.{u}) : Prop := ZFSet.pair x y ∈ R

def tupleLt {d : ZFSet.{u}} {n : ℕ} (R : ZFSet.{u}) (f g : Fin n → ↥d) :=
  ∃ i, (∀ j < i, f j = g j) ∧ earlier R (f i).val (g i).val

theorem tupleOrder {d R : ZFSet.{u}} (h : OnSet d (earlier R)) (n : ℕ) :
    StrictOn (fun _ : Fin n → ↥d => True) (tupleLt R) := by
  induction n with
  | zero =>
    have no (f g : Fin 0 → ↥d) : ¬tupleLt R f g := fun ⟨i,_⟩ => Fin.elim0 i
    exact ⟨fun _ _ _ => no _ _,fun _ _ _ _ => funext fun i => Fin.elim0 i,
      fun _ _ _ t => (no _ _ t).elim,fun _ ⟨x,hx,t⟩ => ⟨x,hx,t,fun _ _ _ => no _ _⟩⟩
  | succ n ih =>
    apply h.blocks (fun f i => (f 0).val = i) (fun f _ => ⟨_,(f 0).prop,rfl⟩)
    · rintro f g _ _ _ _ rfl rfl a
      refine ⟨⟨0,fun j hj => (Fin.not_lt_zero j hj).elim,a⟩,?_⟩
      rintro ⟨j,b,c⟩
      cases j using Fin.cases with
      | zero => exact h.asymm (f 0).prop (g 0).prop a c
      | succ j =>
        have e := b 0 (Nat.succ_pos _)
        rw [e] at a
        exact h.asymm (f 0).prop (f 0).prop a a
    · intro a _
      apply ih.pull (fun f t => t = fun i => f i.succ) (fun _ _ => ⟨_,trivial,rfl⟩)
      · rintro f g t hf hg rfl eq
        funext i
        cases i using Fin.cases with
        | zero => exact Subtype.ext (hf.2.trans hg.2.symm)
        | succ i => exact congrFun eq i
      · rintro f g _ _ hf hg rfl rfl
        have e : f 0 = g 0 := Subtype.ext (hf.2.trans hg.2.symm)
        constructor
        · rintro ⟨i,b,c⟩
          cases i using Fin.cases with
          | zero =>
            rw [e] at c
            exact (h.asymm (g 0).prop (g 0).prop c c).elim
          | succ i => exact ⟨i,fun j hj => b _ (Fin.succ_lt_succ_iff.mpr hj),c⟩
        · rintro ⟨i,b,c⟩
          refine ⟨i.succ,?_,c⟩
          intro j hj
          cases j using Fin.cases with
          | zero => exact e
          | succ j => exact b j (Fin.succ_lt_succ_iff.mp hj)

namespace World
variable (W : World.{u}) {d R : ZFSet.{u}}

/-- Descriptors retain only a natural key (including arity) and the actual
tail of the valuation. All syntax and truth tests run in X. -/
def describes (d y e : ZFSet.{u}) : Prop :=
  ∃ k n c p : W.X, e = ZFSet.pair k.val p.val ∧ W.number k.val (ZFSet.pair n.val c.val) ∧
    n.val ∈ (ω : Ordinal).toZFSet ∧ W.accepted (insert n.val n.val) (numeral 0) c.val ∧
    W.isTuple tailAddr d n.val p.val ∧
    ∀ x : W.X, x.val ∈ y ↔ x.val ∈ d ∧ W.holds d (insert n.val n.val) (numeral 0) c.val
      (insert (ZFSet.pair (freeKey 0) x.val) p.val)

def matchesAt (p q i : ZFSet.{u}) : Prop :=
  ∀ z : W.X, ZFSet.pair (tailAddr i) z.val ∈ p ↔ ZFSet.pair (tailAddr i) z.val ∈ q

def tupleBefore (R p q : ZFSet.{u}) : Prop :=
  ∃ i x y : W.X, i.val ∈ (ω : Ordinal).toZFSet ∧
    ZFSet.pair (tailAddr i.val) x.val ∈ p ∧ ZFSet.pair (tailAddr i.val) y.val ∈ q ∧
    earlier R x.val y.val ∧ ∀ j : W.X, j.val ∈ i.val → W.matchesAt p q j.val

def before (R e f : ZFSet.{u}) : Prop :=
  ∃ k p l q : W.X, e = ZFSet.pair k.val p.val ∧ f = ZFSet.pair l.val q.val ∧
    (k.val ∈ l.val ∨ (k.val = l.val ∧ W.tupleBefore R p.val q.val))

def best (d R x e : ZFSet.{u}) : Prop :=
  W.describes d x e ∧ ∀ f : W.X, W.describes d x f.val → ¬ W.before R f.val e

def newLt (d R x y : ZFSet.{u}) : Prop :=
  ∃ e f : W.X, W.best d R x e.val ∧ W.best d R y f.val ∧ W.before R e.val f.val

theorem hasDescription (d x : W.X) (h : DefinableOver W.A d.val x.val) :
    ∃ e : W.X, W.describes d.val x.val e.val := by
  obtain ⟨n,c,p,hn,hc,hp,ht⟩ := (W.defines_iff x d).mpr h
  have cov : Numbering.Covered (ZFSet.pair n.val c.val) := by
    obtain ⟨a,ha⟩ := mem_ω.mp hn
    rw [ha,← next_num] at hc
    obtain ⟨φ,hφ,_⟩ := W.accepted_iff.mp hc
    rw [ha,← hφ]
    exact (Numbering.num a).pair (Numbering.syntaxCovered φ)
  obtain ⟨k,hk⟩ := W.number_exists ⟨_,W.pair n.prop c.prop⟩ cov
  exact ⟨⟨_,W.pair k.prop p.prop⟩,k,n,c,p,rfl,hk,hn,hc,hp,ht⟩

theorem descriptionUnique {x y : ZFSet.{u}} (hx : x ∈ W.X) (hy : y ∈ W.X)
    {e : ZFSet.{u}} (a : W.describes d x e) (b : W.describes d y e) : x = y := by
  obtain ⟨k,n,c,p,rfl,hk,_,_,_,h⟩ := a
  obtain ⟨l,m,z,q,t,hl,_,_,_,g⟩ := b
  obtain ⟨u,v⟩ := ZFSet.pair_inj.mp t
  rw [← u] at hl
  have w := W.number_inj k ⟨_,W.pair n.prop c.prop⟩ ⟨_,W.pair m.prop z.prop⟩ hk hl
  obtain ⟨i,j⟩ := ZFSet.pair_inj.mp (congrArg Subtype.val w)
  rw [← i,← j,← v] at g
  exact W.ext_in_X hx hy fun x => (h x).trans (g x).symm

theorem tupleRead {n : ℕ} (p : Fin n → ↥d) (i : Fin n) (x : ZFSet.{u}) :
    ZFSet.pair (tailAddr (numeral i)) x ∈ tuple tailAddr p ↔ (p i).val = x :=
  graph_read (fun _ _ e => Fin.ext (tail_inj e)) _ i x

theorem tupleBefore_iff (hd : d ∈ W.X) {n : ℕ} (p q : Fin n → ↥d) :
    W.tupleBefore R (tuple tailAddr p) (tuple tailAddr q) ↔ tupleLt R p q := by
  have same (j : Fin n) :
      W.matchesAt (tuple tailAddr p) (tuple tailAddr q) (numeral j) ↔ p j = q j := by
    simp only [matchesAt,tupleRead]
    exact ⟨fun h => Subtype.ext ((h ⟨_,W.tr.mem_trans (q j).prop hd⟩).mpr rfl),
      fun e z => by rw [e]⟩
  constructor
  · rintro ⟨i,x,y,hi,hp,hq,h,t⟩
    obtain ⟨k,e⟩ := mem_ω.mp hi
    rw [e] at hp hq t
    obtain ⟨j,hj,hx⟩ := pair_mem_graph.mp hp
    obtain rfl := tail_inj hj
    refine ⟨j,fun l hl => (same _).mp
      (t ⟨_,W.num l⟩ (mem_nat.mpr ⟨⟨l,hl⟩,rfl⟩)),?_⟩
    rwa [hx,(tupleRead q j _).mp hq]
  · rintro ⟨j,t,h⟩
    refine ⟨⟨_,W.num j⟩,⟨_,W.tr.mem_trans (p j).prop hd⟩,⟨_,W.tr.mem_trans (q j).prop hd⟩,
      numeral_mem_omega j,(tupleRead p j _).mpr rfl,(tupleRead q j _).mpr rfl,h,?_⟩
    intro i hi
    obtain ⟨l,hl⟩ := mem_nat.mp hi
    rw [hl]
    exact (same ⟨l,l.prop.trans j.prop⟩).mpr (t _ l.prop)

theorem before_pair {i j : ℕ} {p q : ZFSet.{u}} (hp : p ∈ W.X) (hq : q ∈ W.X) :
    W.before R (ZFSet.pair (numeral i) p) (ZFSet.pair (numeral j) q) ↔
      i < j ∨ (i = j ∧ W.tupleBefore R p q) := by
  have lt : numeral.{u} i ∈ numeral j ↔ i < j := by
    rw [numeral,numeral,Ordinal.toZFSet_mem_toZFSet_iff,Nat.cast_lt]
  rw [← lt,← num_eq.{u}]
  constructor
  · rintro ⟨k,x,l,y,h,g,t⟩
    obtain ⟨e,f⟩ := ZFSet.pair_inj.mp h
    obtain ⟨a,b⟩ := ZFSet.pair_inj.mp g
    rwa [e,f,a,b]
  · exact fun t => ⟨⟨_,W.num i⟩,⟨_,hp⟩,⟨_,W.num j⟩,⟨_,hq⟩,rfl,rfl,t⟩

def admissible (d e : ZFSet.{u}) := e ∈ W.X ∧ ∃ x : W.X, W.describes d x.val e

def label (e : ZFSet.{u}) (i : ℕ) := ∃ p : W.X, e = ZFSet.pair (numeral i) p.val

theorem width {e : ZFSet.{u}} {i : ℕ} (h : W.admissible d e) (he : W.label e i) :
    ∃ n : ℕ, ∃ c p : W.X, W.number (numeral i) (ZFSet.pair (numeral n) c.val) ∧
      W.isTuple tailAddr d (numeral n) p.val ∧ e = ZFSet.pair (numeral i) p.val := by
  obtain ⟨_,x,k,n,c,p,rfl,hk,hn,_,hp,_⟩ := h
  obtain ⟨q,t⟩ := he
  obtain ⟨a,_⟩ := ZFSet.pair_inj.mp t
  obtain ⟨m,b⟩ := mem_ω.mp hn
  rw [a,b] at hk
  rw [b] at hp
  exact ⟨m,c,p,hk,hp,by rw [a]⟩

theorem descriptorOrder (hd : d ∈ W.X) (hr : OnSet d (earlier R)) :
    StrictOn (W.admissible d) (W.before R) := by
  apply (StrictOn.ord (fun _ : ℕ => True)).blocks W.label
  · rintro _ ⟨_,x,k,n,c,p,rfl,hk,_⟩
    obtain ⟨i,e⟩ := mem_ω.mp hk.1
    exact ⟨i,trivial,p,by rw [e]⟩
  · rintro e f i j _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ h
    rw [W.before_pair p.prop q.prop,W.before_pair q.prop p.prop]
    exact ⟨.inl h,fun g => g.elim (not_lt_of_ge h.le) (fun t => h.ne t.1.symm)⟩
  · intro i _
    by_cases ex : ∃ e, W.admissible d e ∧ W.label e i
    · obtain ⟨e,h,he⟩ := ex
      obtain ⟨n,c,_,hn,_,_⟩ := W.width h he
      apply (tupleOrder hr n).pull (fun t p => t = ZFSet.pair (numeral i) (tuple tailAddr p))
      · rintro t ⟨ht,lt⟩
        obtain ⟨m,z,q,hm,hq,rfl⟩ := W.width ht lt
        have r := W.number_inj ⟨_,W.num i⟩ ⟨_,W.pair (W.num n) c.prop⟩
          ⟨_,W.pair (W.num m) z.prop⟩ hn hm
        obtain rfl := numeral_injective (ZFSet.pair_inj.mp (congrArg Subtype.val r)).1
        obtain ⟨v,hv⟩ := (W.tuple_iff hd q.prop tail_inj).mp hq
        exact ⟨v,trivial,by rw [hv]⟩
      · exact fun _ _ a b => a.trans b.symm
      · rintro _ _ p q ht hu rfl rfl
        rw [W.before_pair (W.coords ht.1.1).2 (W.coords hu.1.1).2,W.tupleBefore_iff hd]
        simp
    · have no : ∀ e, ¬(W.admissible d e ∧ W.label e i) := fun e a => ex ⟨e,a⟩
      exact ⟨fun hx => (no _ hx).elim,fun hx => (no _ hx).elim,fun hx => (no _ hx).elim,
        fun _ ⟨_,hx,_⟩ => (no _ hx).elim⟩

theorem best_exists (hd : d ∈ W.X) (hr : OnSet d (earlier R)) (x : W.X)
    (h : DefinableOver W.A d x.val) :
    ∃! e : W.X, W.best d R x.val e.val := by
  have H := W.descriptorOrder hd hr
  obtain ⟨f,hf⟩ := W.hasDescription ⟨_,hd⟩ x h
  obtain ⟨e,he,t,l⟩ := H.least (W.describes d x.val) ⟨f.val,⟨f.prop,x,hf⟩,hf⟩
  exact ⟨⟨_,he.1⟩,⟨t,fun g hg => l _ ⟨g.prop,x,hg⟩ hg⟩,fun g hg => Subtype.ext
    (H.total ⟨g.prop,x,hg.1⟩ he (l _ ⟨g.prop,x,hg.1⟩ hg.1) (hg.2 ⟨_,he.1⟩ t))⟩

theorem newOrder (hd : d ∈ W.X) (hr : OnSet d (earlier R)) {P : ZFSet.{u} → Prop}
    (hp : ∀ x, P x → x ∈ W.X ∧ DefinableOver W.A d x) :
    StrictOn P (W.newLt d R) := by
  apply (W.descriptorOrder hd hr).pull (fun x e => e ∈ W.X ∧ W.best d R x e)
  · intro x hx
    obtain ⟨u,t⟩ := hp x hx
    obtain ⟨e,b,_⟩ := W.best_exists hd hr ⟨x,u⟩ t
    exact ⟨e.val,⟨e.prop,⟨x,u⟩,b.1⟩,e.prop,b⟩
  · exact fun hx hy a b => W.descriptionUnique (hp _ hx).1 (hp _ hy).1 a.2.1 b.2.1
  · rintro x y a b hx hy ⟨ha,u⟩ ⟨hb,v⟩
    refine ⟨?_,fun t => ⟨⟨_,ha⟩,⟨_,hb⟩,u,v,t⟩⟩
    rintro ⟨e,f,m,n,t⟩
    have eq (x : ZFSet.{u}) (p : P x) := W.best_exists hd hr ⟨x,(hp _ p).1⟩ (hp _ p).2
    have ea : e = (⟨_,ha⟩ : W.X) := (eq x hx).unique m u
    have fb : f = (⟨_,hb⟩ : W.X) := (eq y hy).unique n v
    rwa [ea,fb] at t

/-- Only comparisons on the previous stage enter the least-description test. -/
theorem before_congr {S e f x y : ZFSet.{u}}
    (agree : ∀ i ∈ d, ∀ j ∈ d, earlier R i j ↔ earlier S i j)
    (he : W.describes d x e) (hf : W.describes d y f) :
    W.before R e f ↔ W.before S e f := by
  obtain ⟨_,_,_,p,rfl,_,_,_,hp,_⟩ := he
  obtain ⟨_,_,_,q,rfl,_,_,_,hq,_⟩ := hf
  have read {t n : W.X} (h : W.isTuple tailAddr d n.val t.val) {i v : ZFSet.{u}}
      (hv : ZFSet.pair i v ∈ t.val) : v ∈ d := by
    obtain ⟨_,z,_,hz,b⟩ := h.2 ⟨_,W.tr.mem_trans hv t.prop⟩ hv
    exact (ZFSet.pair_inj.mp b).2.symm ▸ hz
  unfold before
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun a => and_congr_right fun b => or_congr_right (and_congr_right fun _ => ?_)
  rw [← (ZFSet.pair_inj.mp a).2,← (ZFSet.pair_inj.mp b).2]
  unfold tupleBefore
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun l => and_congr_right fun r =>
      and_congr (agree _ (read hp l) _ (read hq r)) Iff.rfl

theorem newLt_congr {S : ZFSet.{u}} (x y : ZFSet.{u})
    (agree : ∀ i ∈ d, ∀ j ∈ d, earlier R i j ↔ earlier S i j) :
    W.newLt d R x y ↔ W.newLt d S x y := by
  have h (z e : ZFSet.{u}) : W.best d R z e ↔ W.best d S z e :=
    and_congr_right fun he => forall_congr' fun _ => forall_congr' fun hf =>
      not_congr (W.before_congr agree hf he)
  unfold newLt
  refine exists_congr fun e => exists_congr fun f => ?_
  rw [← h,← h]
  exact and_congr_right fun a => and_congr_right fun b => W.before_congr agree a.1 b.1

end World

namespace DP
variable {I : Type} {d R x y e f i : Fn.{u} I}

theorem describes (hd : DF d) (hy : DF y) (he : DF e) :
    DP (I := I) (fun W v => W.describes (d W v) (y W v) (e W v)) := by
  have k := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up.up
  have n := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up.up
  have c := (DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have p := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have z := DF.var.{u} (I := ((((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have D := hd.up.up.up.up
  have a := accepted (n.ins n) (DF.num 0) c
  have b := tuple tailAddr (fun j => (DF.num 0).pair (j.ins j)) D n p
  have g := (((DF.num 0).pair (DF.num 0)).pair z).ins p.up
  have t := holds D.up (n.ins n).up (DF.num 0) c.up g
  have h := ((z.mem hy.up.up.up.up.up).iff ((z.mem D.up).and t)).all
  exact ((he.up.up.up.up.eq (k.pair p)).and ((number k (n.pair c)).and
    ((n.mem DF.omega).and (a.and (b.and h))))).ex.ex.ex.ex

theorem earlier (hr : DF R) (hx : DF x) (hy : DF y) :
    DP (I := I) (fun W v => Internal.earlier (R W v) (x W v) (y W v)) :=
  (hx.pair hy).mem hr

theorem matchesAt (he : DF e) (hf : DF f) (hi : DF i) :
    DP (I := I) (fun W v => W.matchesAt (e W v) (f W v) (i W v)) := by
  have z := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have r := ((DF.num 0).pair (hi.ins hi)).up.pair z
  exact ((r.mem he.up).iff (r.mem hf.up)).all

theorem tupleBefore (hr : DF R) (he : DF e) (hf : DF f) :
    DP (I := I) (fun W v => W.tupleBefore (R W v) (e W v) (f W v)) := by
  have k := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up
  have a := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have b := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have j := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have w := (DF.num 0).pair (k.ins k)
  have same := ((j.mem k.up).imp (matchesAt he.up.up.up.up hf.up.up.up.up j)).all
  exact ((k.mem DF.omega).and (((w.pair a).mem he.up.up.up).and
    (((w.pair b).mem hf.up.up.up).and ((earlier hr.up.up.up a b).and same)))).ex.ex.ex

theorem before (hr : DF R) (he : DF e) (hf : DF f) :
    DP (I := I) (fun W v => W.before (R W v) (e W v) (f W v)) := by
  have k := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up.up
  have p := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up.up
  have l := (DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have q := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have t := (k.mem l).or ((k.eq l).and (tupleBefore hr.up.up.up.up p q))
  exact ((he.up.up.up.up.eq (k.pair p)).and ((hf.up.up.up.up.eq (l.pair q)).and t)).ex.ex.ex.ex

theorem best (hd : DF d) (hr : DF R) (hx : DF x) (he : DF e) :
    DP (I := I) (fun W v => W.best (d W v) (R W v) (x W v) (e W v)) := by
  have g := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (describes hd hx he).and
    ((describes hd.up hx.up g).imp (before hr.up g he.up).neg).all

theorem newLt (hd : DF d) (hr : DF R) (hx : DF x) (hy : DF y) :
    DP (I := I) (fun W v => W.newLt (d W v) (R W v) (x W v) (y W v)) := by
  have a := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have b := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((best hd.up.up hr.up.up hx.up.up a).and
    ((best hd.up.up hr.up.up hy.up.up b).and (before hr.up.up a b))).ex.ex

end DP

end IU.CardinalFoundation.Relative.Internal
