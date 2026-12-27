import IUActualRelativeLevelSchemas
import IUActualIndiscernibleInternalTests

/-! Syntax certificates and local truth tables on a relative constructible level.
The public syntax and rule relation are unchanged. All object witnesses live in X. -/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open FirstOrder FirstOrder.Language Mark IndiscernibleTerms Inside
open scoped Ordinal
universe u

/-- Bundle just the hypotheses of the relative schemes. -/
structure World where
  level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}
  A : ZFSet.{u}
  κ : Cardinal.{u}
  γ : Ordinal.{u}
  H : LevelObservation level
  inc : κ.IsInaccessible
  good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord
  bound : A ⊆ γ.toZFSet
  small : γ < κ.ord

namespace World
variable (W : World.{u}) {x y z : ZFSet.{u}}

def X := W.level W.A W.κ.ord

theorem tr : W.X.IsTransitive := W.H.transitive _ _
theorem pred : W.A ∈ W.X := W.H.bounded_predicate_mem W.inc W.bound W.small

theorem omega_mem : (ω : Ordinal.{u}).toZFSet ∈ W.X := by
  apply (W.H.toZFSet_mem_iff W.A).mpr
  rw [Cardinal.lt_ord, Ordinal.card_omega0]
  exact W.inc.aleph0_lt

theorem num (n : ℕ) : numeral n ∈ W.X := W.tr.mem_trans (numeral_mem_omega n) W.omega_mem

theorem empty : (∅ : ZFSet) ∈ W.X := by simpa [numeral] using W.num 0

/-- Bound two parameters by a single actual earlier level. -/
theorem cut (hx : x ∈ W.X) (hy : y ∈ W.X) :
    ∃ Y ∈ W.X, Y.IsTransitive ∧ x ∈ Y ∧ y ∈ Y ∧
      ∀ z, DefinableOver W.A Y z → z ∈ W.X := by
  obtain ⟨i, hi, _, hd, hp, _⟩ := W.H.finite_parameter_cut W.inc W.good W.bound W.small
    ⟨x,hx⟩ (m := 1) (fun _ => ⟨y,hy⟩)
  exact ⟨_, W.H.monotone _ hi.le (W.H.mem_succ _ i), W.H.transitive _ _, hd, hp 0,
    fun _ h => W.H.monotone _ hi.le ((W.H.succ _ i _).mpr h)⟩

theorem ins (hx : x ∈ W.X) (hy : y ∈ W.X) : insert x y ∈ W.X := by
  obtain ⟨Y, _, ht, h, g, close⟩ := W.cut hx hy
  let := structureOn W.A Y
  apply close
  refine ⟨fun _ hz => (ZFSet.mem_insert_iff.mp hz).elim (fun e => e.symm ▸ h)
    (fun t => ht.mem_trans t g), 2,
    (Term.var 0).equal (.var 1) ⊔ Relations.formula₂ Rel.mem (.var 0) (.var 2),
    ![⟨x,h⟩,⟨y,g⟩], fun a => ?_⟩
  rw [ZFSet.mem_insert_iff, Formula.realize_sup, Formula.realize_equal, Formula.realize_rel₂]
  exact or_congr ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩ Iff.rfl

theorem singleton (hx : x ∈ W.X) : ({x} : ZFSet) ∈ W.X := W.ins hx W.empty

theorem pair (hx : x ∈ W.X) (hy : y ∈ W.X) : ZFSet.pair x y ∈ W.X :=
  W.ins (W.singleton hx) (W.singleton (W.ins hx (W.singleton hy)))

theorem big (hx : x ∈ W.X) : ZFSet.sUnion x ∈ W.X := by
  obtain ⟨Y, _, ht, h, _, close⟩ := W.cut hx hx
  let := structureOn W.A Y
  apply close
  refine ⟨?_, 1, existsSecond (Relations.formula₂ Rel.mem (.var 1) (.var 2) ⊓
    Relations.formula₂ Rel.mem (.var 0) (.var 1)), (fun _ => ⟨x,h⟩), fun a => ?_⟩
  · intro z hz
    obtain ⟨b, hb, hz⟩ := ZFSet.mem_sUnion.mp hz
    exact ht.mem_trans hz (ht.mem_trans hb h)
  · rw [ZFSet.mem_sUnion, realize_existsSecond]
    simp only [Formula.realize_inf, Formula.realize_rel₂]
    exact ⟨fun ⟨b,hb,hz⟩ => ⟨⟨b, ht.mem_trans hb h⟩, hb, hz⟩,
      fun ⟨b,hb,hz⟩ => ⟨b.val,hb,hz⟩⟩

theorem join (hx : x ∈ W.X) (hy : y ∈ W.X) : x ∪ y ∈ W.X := by
  rw [← ZFSet.sUnion_pair]
  exact W.big (W.ins hx (W.singleton hy))

theorem coords (h : ZFSet.pair x y ∈ W.X) : x ∈ W.X ∧ y ∈ W.X := by
  have hxy : ({x,y} : ZFSet) ∈ W.X := W.tr.mem_trans (ZFSet.mem_pair.mpr (.inr rfl)) h
  exact ⟨W.tr.mem_trans (ZFSet.mem_pair.mpr (.inl rfl)) hxy,
    W.tr.mem_trans (ZFSet.mem_pair.mpr (.inr rfl)) hxy⟩

end World

theorem next_num (k : ℕ) : numeral.{u} (k+1) = insert (numeral k) (numeral k) := by
  unfold numeral
  rw [Nat.cast_succ, Ordinal.toZFSet_add_one]

theorem mem_nat {x : ZFSet.{u}} {m : ℕ} :
    x ∈ numeral m ↔ ∃ i : Fin m, x = numeral i.val := by
  constructor
  · intro hx
    obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (hb.trans (Ordinal.natCast_lt_omega0 m))
    exact ⟨⟨n,Nat.cast_lt.mp hb⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr i.prop)

theorem mem_ω {x : ZFSet.{u}} :
    x ∈ (ω : Ordinal).toZFSet ↔ ∃ n : ℕ, x = numeral n := by
  rw [Ordinal.mem_toZFSet_iff]
  exact ⟨fun ⟨o,h,e⟩ => by obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp h; exact ⟨n,e.symm⟩,
    fun ⟨n,e⟩ => ⟨_,Ordinal.natCast_lt_omega0 n,e.symm⟩⟩

/- The quantifiers in the graph calculus range over the literal X. The
formula is fixed before quantifying over all admissible worlds. -/
local instance structureOnX (W : World.{u}) : language.Structure ↥W.X := structureOn W.A W.X

abbrev Val (I : Type) (W : World.{u}) := I → ↥W.X
abbrev Fn (I : Type) := ∀ W : World.{u}, Val I W → ZFSet.{u}
abbrev Pr (I : Type) := ∀ W : World.{u}, Val I W → Prop

variable {I J : Type} {f g : Fn.{u} I} {P Q : Pr.{u} I}

def DP (P : Pr.{u} I) : Prop :=
  ∃ φ : language.Formula I, ∀ (W : World.{u}) (v : Val I W),
    @Formula.Realize language _ (structureOn W.A W.X) _ φ v ↔ P W v

def DF (f : Fn.{u} I) : Prop :=
  (∀ W v, f W v ∈ W.X) ∧ DP (I := I ⊕ Fin 1) (fun W v =>
    (v (.inr 0)).val = f W (v ∘ Sum.inl))

namespace DP

theorem congr (h : DP P) (e : ∀ W v, P W v ↔ Q W v) : DP Q := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ, fun W v => (hφ W v).trans (e W v)⟩

theorem and (hp : DP P) (hq : DP Q) : DP (I := I) (fun W v => P W v ∧ Q W v) := by
  obtain ⟨φ,hφ⟩ := hp
  obtain ⟨ψ,hψ⟩ := hq
  refine ⟨φ ⊓ ψ, fun W v => ?_⟩
  rw [Formula.realize_inf,hφ,hψ]

theorem or (hp : DP P) (hq : DP Q) : DP (I := I) (fun W v => P W v ∨ Q W v) := by
  obtain ⟨φ,hφ⟩ := hp
  obtain ⟨ψ,hψ⟩ := hq
  refine ⟨φ ⊔ ψ, fun W v => ?_⟩
  rw [Formula.realize_sup,hφ,hψ]

theorem imp (hp : DP P) (hq : DP Q) : DP (I := I) (fun W v => P W v → Q W v) := by
  obtain ⟨φ,hφ⟩ := hp
  obtain ⟨ψ,hψ⟩ := hq
  refine ⟨φ.imp ψ, fun W v => ?_⟩
  rw [Formula.realize_imp,hφ,hψ]

theorem iff (hp : DP P) (hq : DP Q) : DP (I := I) (fun W v => P W v ↔ Q W v) := by
  obtain ⟨φ,hφ⟩ := hp
  obtain ⟨ψ,hψ⟩ := hq
  refine ⟨φ.iff ψ, fun W v => ?_⟩
  rw [Formula.realize_iff,hφ,hψ]

theorem neg (hp : DP P) : DP (I := I) (fun W v => ¬ P W v) := by
  obtain ⟨φ,hφ⟩ := hp
  refine ⟨φ.not, fun W v => ?_⟩
  rw [Formula.realize_not,hφ]

theorem alls [Finite J] {B : Pr.{u} (I ⊕ J)} (hp : DP B) :
    DP (I := I) (fun W v => ∀ w, B W (Sum.elim v w)) := by
  obtain ⟨φ,hφ⟩ := hp
  refine ⟨φ.iAlls J, fun W v => ?_⟩
  simp only [Formula.realize_iAlls,hφ]

theorem exs [Finite J] {B : Pr.{u} (I ⊕ J)} (hp : DP B) :
    DP (I := I) (fun W v => ∃ w, B W (Sum.elim v w)) := by
  obtain ⟨φ,hφ⟩ := hp
  refine ⟨φ.iExs J, fun W v => ?_⟩
  simp only [Formula.realize_iExs,hφ]

theorem all {B : Pr.{u} (I ⊕ Fin 1)} (hp : DP B) :
    DP (I := I) (fun W v => ∀ x : W.X, B W (Sum.elim v (fun _ => x))) := by
  apply hp.alls.congr
  intro W v
  constructor
  · exact fun h x => h (fun _ => x)
  · intro h w
    have e : w = fun _ => w 0 := funext fun i => congrArg w (Subsingleton.elim i 0)
    rw [e]
    exact h (w 0)

theorem ex {B : Pr.{u} (I ⊕ Fin 1)} (hp : DP B) :
    DP (I := I) (fun W v => ∃ x : W.X, B W (Sum.elim v (fun _ => x))) := by
  apply hp.exs.congr
  intro W v
  constructor
  · rintro ⟨w,hw⟩
    have e : w = fun _ => w 0 := funext fun i => congrArg w (Subsingleton.elim i 0)
    exact ⟨w 0,e ▸ hw⟩
  · rintro ⟨x,hx⟩
    exact ⟨fun _ => x,hx⟩

end DP

namespace DF
theorem var (i : I) : DF.{u} (I := I) (fun _ v => (v i).val) := by
  refine ⟨fun _ v => (v i).property, (Term.var (.inr 0)).equal (.var (.inl i)), fun W v => ?_⟩
  rw [Formula.realize_equal]
  exact Subtype.ext_iff

theorem re (hf : DF f) (ρ : I → J) : DF (I := J) (fun W v => f W (v ∘ ρ)) := by
  obtain ⟨φ,hφ⟩ := hf.2
  refine ⟨fun W v => hf.1 _ _, φ.relabel (Sum.map ρ id), fun W v => ?_⟩
  rw [Formula.realize_relabel,hφ]
  rfl

theorem up (hf : DF f) : DF (I := I ⊕ Fin 1) (fun W v => f W (v ∘ Sum.inl)) :=
  hf.re Sum.inl

theorem combine (hf : DF f) (hg : DF g)
    (B : ∀ W : World.{u}, Val I W → ZFSet.{u} → ZFSet.{u} → Prop)
    (θ : language.Formula (I ⊕ Fin 2))
    (hθ : ∀ (W : World.{u}) v (w : Fin 2 → ↥W.X),
      @Formula.Realize language _ (structureOn W.A W.X) _ θ
        (Sum.elim v w) ↔ B W v (w 0).val (w 1).val) :
    DP (I := I) (fun W v => B W v (f W v) (g W v)) := by
  obtain ⟨φ,hφ⟩ := hf.2
  obtain ⟨ψ,hψ⟩ := hg.2
  let pick (j : Fin 2) : I ⊕ Fin 1 → I ⊕ Fin 2 := Sum.elim Sum.inl (fun _ => .inr j)
  refine ⟨((φ.relabel (pick 0)) ⊓ (ψ.relabel (pick 1) ⊓ θ)).iExs (Fin 2), fun W v => ?_⟩
  simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel, hφ, hψ, hθ]
  change (∃ w : Fin 2 → ↥W.X, (w 0).val = f W v ∧ (w 1).val = g W v ∧
      B W v (w 0).val (w 1).val) ↔ _
  constructor
  · rintro ⟨w, hf', hg', h⟩
    rwa [hf', hg'] at h
  · exact fun h => ⟨![⟨_,hf.1 W v⟩, ⟨_,hg.1 W v⟩], rfl, rfl, h⟩

theorem mem (hf : DF f) (hg : DF g) : DP (I := I) (fun W v => f W v ∈ g W v) := by
  apply combine hf hg (fun _ _ x y => x ∈ y)
    (Relations.formula₂ (L := language) Rel.mem (.var (.inr 0)) (.var (.inr 1)))
  intro W v w
  rw [Formula.realize_rel₂]
  rfl

theorem eq (hf : DF f) (hg : DF g) : DP (I := I) (fun W v => f W v = g W v) := by
  apply combine hf hg (fun _ _ x y => x = y) ((Term.var (.inr 0)).equal (.var (.inr 1)))
  intro W v w
  rw [Formula.realize_equal]
  exact Subtype.ext_iff

/-- Extensional comparison over all internal elements is exact by transitivity. -/
theorem ext {h : Fn.{u} I} (hh : ∀ W v, h W v ∈ W.X)
    (test : DP (I := I ⊕ Fin 1) (fun W v => (v (.inr 0)).val ∈ h W (v ∘ Sum.inl))) :
    DF h := by
  refine ⟨hh, ?_⟩
  obtain ⟨φ,hφ⟩ := test
  let ρ : I ⊕ Fin 1 → (I ⊕ Fin 1) ⊕ Fin 1 := Sum.map Sum.inl id
  let e : language.Formula ((I ⊕ Fin 1) ⊕ Fin 1) :=
    Relations.formula₂ Rel.mem (.var (.inr 0)) (.var (.inl (.inr 0)))
  refine ⟨(e.iff (φ.relabel ρ)).iAlls (Fin 1), fun W v => ?_⟩
  simp only [e, Formula.realize_iAlls, Formula.realize_iff, Formula.realize_rel₂,
    Formula.realize_relabel, hφ]
  change (∀ w : Fin 1 → ↥W.X, (w 0).val ∈ (v (.inr 0)).val ↔
    (w 0).val ∈ h W (v ∘ Sum.inl)) ↔ _
  constructor
  · intro t
    apply ZFSet.ext
    intro z
    exact ⟨fun hz => (t (fun _ => ⟨_, W.tr.mem_trans hz (v (.inr 0)).property⟩)).mp hz,
      fun hz => (t (fun _ => ⟨_, W.tr.mem_trans hz (hh _ _)⟩)).mpr hz⟩
  · intro t w
    rw [t]

theorem ins (hf : DF f) (hg : DF g) : DF (I := I) (fun W v => insert (f W v) (g W v)) := by
  apply ext (fun W v => W.ins (hf.1 W v) (hg.1 W v))
  have x := var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((x.eq hf.up).or (x.mem hg.up)).congr (fun _ _ => ZFSet.mem_insert_iff.symm)

theorem zero : DF.{u} (I := I) (fun _ _ => ∅) := by
  apply ext (fun W _ => W.empty)
  have x := var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (x.eq x).neg.congr (by intros; simp)

theorem pred : DF.{u} (I := I) (fun W _ => W.A) := by
  apply ext (fun W _ => W.pred)
  refine ⟨Relations.formula₁ Rel.pred (.var (.inr 0)), fun W v => ?_⟩
  rw [Formula.realize_rel₁]
  rfl

theorem num (n : ℕ) : DF.{u} (I := I) (fun _ _ => numeral n) := by
  induction n with
  | zero => simpa [numeral] using zero.{u} (I := I)
  | succ n ih => simp only [next_num]; exact ih.ins ih

theorem pair (hf : DF f) (hg : DF g) : DF (I := I) (fun W v => ZFSet.pair (f W v) (g W v)) :=
  (hf.ins zero).ins ((hf.ins (hg.ins zero)).ins zero)

theorem node {h : Fn.{u} I} (hf : DF f) (hg : DF g) (hh : DF h) :
    DF (I := I) (fun W v => Inside.node (f W v) (g W v) (h W v)) := hf.pair (hg.pair hh)

theorem key {x e : Fn.{u} I} (hf : DF f) (hg : DF g) (hx : DF x) (he : DF e) :
    DF (I := I) (fun W v => Inside.key (f W v) (g W v) (x W v) (e W v)) :=
  (hf.pair hg).pair (hx.pair he)
end DF

namespace World
variable (W : World.{u}) {m k : ℕ} {x y z : ZFSet.{u}}

def inductiveSet (s : ZFSet.{u}) : Prop :=
  numeral 0 ∈ s ∧ ∀ x : W.X, x.val ∈ s → insert x.val x.val ∈ s

/-- ω is the least inductive set even when the candidates range only over X. -/
theorem least (x : W.X) :
    (∀ s : W.X, W.inductiveSet s.val → x.val ∈ s.val) ↔ x.val ∈ (ω : Ordinal).toZFSet := by
  constructor
  · intro h
    apply h ⟨_,W.omega_mem⟩
    refine ⟨numeral_mem_omega 0, fun z hz => ?_⟩
    obtain ⟨n,en⟩ := mem_ω.mp hz
    change insert z.val z.val ∈ (ω : Ordinal).toZFSet
    rw [en, ← next_num]
    exact numeral_mem_omega _
  · intro hx s hs
    obtain ⟨n,h⟩ := mem_ω.mp hx
    rw [h]
    clear h
    induction n with
    | zero => exact hs.1
    | succ n ih => rw [next_num]; exact hs.2 ⟨_,W.num n⟩ ih

def legal (m k x : ZFSet.{u}) : Prop :=
  ∃ i : W.X, (i.val ∈ m ∧ x = ZFSet.pair (numeral 0) i.val) ∨
    (i.val ∈ k ∧ x = ZFSet.pair (numeral 1) i.val)

theorem legal_iff :
    W.legal (numeral m) (numeral k) x ↔ ∃ t : language.Term (Fin m ⊕ Fin k), operand t = x := by
  constructor
  · rintro ⟨i,⟨h,rfl⟩|⟨h,rfl⟩⟩
    · obtain ⟨j,hj⟩ := mem_nat.mp h
      rw [hj]
      exact ⟨.var (.inl j),rfl⟩
    · obtain ⟨j,hj⟩ := mem_nat.mp h
      rw [hj]
      exact ⟨.var (.inr j),rfl⟩
  · rintro ⟨t,rfl⟩
    cases t with
    | func r => exact Empty.elim r
    | var i =>
      cases i with
      | inl j => exact ⟨⟨_,W.num j.val⟩,.inl ⟨mem_nat.mpr ⟨j,rfl⟩,rfl⟩⟩
      | inr j => exact ⟨⟨_,W.num j.val⟩,.inr ⟨mem_nat.mpr ⟨j,rfl⟩,rfl⟩⟩

theorem operand_mem (t : language.Term (Fin m ⊕ Fin k)) : operand t ∈ W.X := by
  cases t with
  | func r => exact Empty.elim r
  | var i => cases i <;> exact W.pair (W.num _) (W.num _)

theorem code_mem (φ : language.BoundedFormula (Fin m) k) : syntaxCode φ ∈ W.X := by
  induction φ with
  | falsum => exact W.pair (W.num _) (W.pair (W.num _) (W.num _))
  | equal a b => exact W.pair (W.num _) (W.pair (W.operand_mem a) (W.operand_mem b))
  | rel r t =>
    cases r
    · exact W.pair (W.num _) (W.pair (W.operand_mem (t 0)) (W.operand_mem (t 1)))
    · exact W.pair (W.num _) (W.pair (W.operand_mem (t 0)) (W.operand_mem (t 0)))
  | imp _ _ ih jh => exact W.pair (W.num _) (W.pair ih jh)
  | all _ ih => exact W.pair (W.num _) (W.pair (W.pair (W.num _) (W.num _)) ih)

/-- The two constructor arguments must occur literally in the root node.
The parse table keys include the bound width. The strict rank decrease of
child codes gives a well-founded dependency order without extra counters. -/
def step (m S k c : ZFSet.{u}) : Prop :=
  ∃ a b : W.X,
    c = node (numeral 0) (numeral 0) (numeral 0) ∨
    ((c = node (numeral 1) a.val b.val ∨ c = node (numeral 2) a.val b.val) ∧
      W.legal m k a.val ∧ W.legal m k b.val) ∨
    (c = node (numeral 3) a.val a.val ∧ W.legal m k a.val) ∨
    (c = node (numeral 4) a.val b.val ∧ ZFSet.pair k a.val ∈ S ∧ ZFSet.pair k b.val ∈ S) ∨
    (c = node (numeral 5) (ZFSet.pair (numeral 1) k) b.val ∧
      ZFSet.pair (insert k k) b.val ∈ S)

def parse (m S : ZFSet.{u}) : Prop :=
  ∀ j c : W.X, ZFSet.pair j.val c.val ∈ S → W.step m S j.val c.val

def accepted (m k c : ZFSet.{u}) : Prop :=
  ∃ S : W.X, W.parse m S.val ∧ ZFSet.pair k c ∈ S.val

theorem grow {m S T j c : ZFSet.{u}} (h : W.step m S j c) (st : S ⊆ T) :
    W.step m T j c := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a,b,?_⟩
  exact h.imp_right fun h => h.imp_right fun h => h.imp_right fun h =>
    h.imp (fun t => ⟨t.1,st t.2.1,st t.2.2⟩) (fun t => ⟨t.1,st t.2⟩)

theorem grow_table {m S T : ZFSet.{u}} (hs : W.parse m S) (ht : W.parse m T) :
    W.parse m (S ∪ T) := by
  intro j c h
  rcases ZFSet.mem_union.mp h with h | h
  · exact W.grow (hs j c h) fun _ hz => ZFSet.mem_union.mpr (.inl hz)
  · exact W.grow (ht j c h) fun _ hz => ZFSet.mem_union.mpr (.inr hz)

theorem adjoin {m S j c : ZFSet.{u}} (hs : S ∈ W.X) (hj : j ∈ W.X) (hc : c ∈ W.X)
    (ht : W.parse m S) (st : W.step m S j c) : W.accepted m j c := by
  refine ⟨⟨_,W.ins (W.pair hj hc) hs⟩, ?_, ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
  intro a b h
  apply W.grow (S := S) _ (fun _ hz => ZFSet.mem_insert_iff.mpr (.inr hz))
  rcases ZFSet.mem_insert_iff.mp h with h|h
  · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp h
    exact st
  · exact ht a b h

theorem parse_complete (φ : language.BoundedFormula (Fin m) k) :
    W.accepted (numeral m) (numeral k) (syntaxCode φ) := by
  have leaf : W.parse (numeral m) ∅ := by intro j c; simp
  have a : W.X := ⟨_,W.empty⟩
  have legal (k : ℕ) (t : language.Term (Fin m ⊕ Fin k)) :=
    (W.legal_iff (m := m) (k := k) (x := operand t)).mpr ⟨t,rfl⟩
  induction φ with
  | falsum =>
    exact W.adjoin W.empty (W.num _) (W.code_mem _) leaf ⟨a,a,.inl rfl⟩
  | equal t s =>
    exact W.adjoin W.empty (W.num _) (W.code_mem _) leaf
      ⟨⟨_,W.operand_mem t⟩,⟨_,W.operand_mem s⟩,.inr (.inl ⟨.inl rfl,legal _ t,legal _ s⟩)⟩
  | rel r t =>
    cases r
    · exact W.adjoin W.empty (W.num _) (W.code_mem _) leaf
        ⟨⟨_,W.operand_mem (t 0)⟩,⟨_,W.operand_mem (t 1)⟩,
          .inr (.inl ⟨.inr rfl,legal _ _,legal _ _⟩)⟩
    · exact W.adjoin W.empty (W.num _) (W.code_mem _) leaf
        ⟨⟨_,W.operand_mem (t 0)⟩,a,.inr (.inr (.inl ⟨rfl,legal _ _⟩))⟩
  | imp f g ih jh =>
    obtain ⟨S,hs,fs⟩ := ih
    obtain ⟨T,ht,gt⟩ := jh
    exact W.adjoin (W.join S.property T.property) (W.num _) (W.code_mem _) (W.grow_table hs ht)
      ⟨⟨_,W.code_mem f⟩,⟨_,W.code_mem g⟩,.inr (.inr (.inr (.inl
        ⟨rfl,ZFSet.mem_union.mpr (.inl fs),ZFSet.mem_union.mpr (.inr gt)⟩)))⟩
  | all f ih =>
    obtain ⟨S,hs,fs⟩ := ih
    rw [next_num] at fs
    exact W.adjoin S.property (W.num _) (W.code_mem _) hs
      ⟨a,⟨_,W.code_mem f⟩,.inr (.inr (.inr (.inr ⟨rfl,fs⟩)))⟩

theorem below (a b c : ZFSet.{u}) :
    b.rank < (node a b c).rank ∧ c.rank < (node a b c).rank := by
  have parts (v w : ZFSet.{u}) :
      v.rank < (ZFSet.pair v w).rank ∧ w.rank < (ZFSet.pair v w).rank := by
    have h : ({v,w} : ZFSet) ∈ ZFSet.pair v w := ZFSet.mem_pair.mpr (.inr rfl)
    have e := ZFSet.rank_lt_of_mem h
    exact ⟨(ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (.inl rfl) : v ∈ ({v,w} : ZFSet))).trans e,
      (ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (.inr rfl) : w ∈ ({v,w} : ZFSet))).trans e⟩
  exact ⟨(parts b c).1.trans (parts a _).2,(parts b c).2.trans (parts a _).2⟩

theorem decode {S : W.X} (hs : W.parse (numeral m) S.val)
    (h : ZFSet.pair (numeral k) z ∈ S.val) :
    ∃ φ : language.BoundedFormula (Fin m) k, syntaxCode φ = z := by
  induction z using (InvImage.wf ZFSet.rank wellFounded_lt).induction generalizing k with
  | h z ih =>
    have hz := (W.coords (W.tr.mem_trans h S.property)).2
    obtain ⟨a,b,H⟩ := hs ⟨_,W.num k⟩ ⟨_,hz⟩ h
    change z = _ ∨ ((z = _ ∨ z = _) ∧ _) ∨ (z = _ ∧ _) ∨ (z = _ ∧ _) ∨ (z = _ ∧ _) at H
    rcases H with h0 | ⟨h1,ha,hb⟩ | ⟨h3,ha⟩ | ⟨h4,ha,hb⟩ | ⟨h5,hb⟩
    · exact ⟨.falsum,h0.symm⟩
    · obtain ⟨p,hp⟩ := W.legal_iff.mp ha
      obtain ⟨q,hq⟩ := W.legal_iff.mp hb
      rcases h1 with h1|h1
      · exact ⟨.equal p q, by rw [syntaxCode,hp,hq,h1]⟩
      · exact ⟨.rel Rel.mem ![p,q], by change node _ (operand p) (operand q) = _; rw [hp,hq,h1]⟩
    · obtain ⟨p,hp⟩ := W.legal_iff.mp ha
      exact ⟨.rel Rel.pred ![p], by change node _ (operand p) (operand p) = _; rw [hp,h3]⟩
    · subst z
      obtain ⟨p,hp⟩ := ih a.val (below _ _ _).1 ha
      obtain ⟨q,hq⟩ := ih b.val (below _ _ _).2 hb
      exact ⟨.imp p q,by rw [syntaxCode,hp,hq]⟩
    · subst z
      rw [← next_num] at hb
      obtain ⟨p,hp⟩ := ih b.val (below _ _ _).2 hb
      exact ⟨.all p,by rw [syntaxCode,hp]; rfl⟩

theorem accepted_iff :
    W.accepted (numeral m) (numeral k) z ↔
      ∃! φ : language.BoundedFormula (Fin m) k, syntaxCode φ = z := by
  constructor
  · rintro ⟨S,hs,h⟩
    obtain ⟨φ,hφ⟩ := W.decode hs h
    exact ⟨φ,hφ,fun _ e => syntaxCode_injective (e.trans hφ.symm)⟩
  · rintro ⟨φ,rfl,_⟩
    exact W.parse_complete φ

end World

namespace DF
theorem omega : DF.{u} (I := I) (fun _ _ => (ω : Ordinal).toZFSet) := by
  apply ext (fun W _ => W.omega_mem)
  have x := var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have s := var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have ind := ((num 0).mem s).and (((y.mem s.up).imp ((y.ins y).mem s.up)).all)
  exact (ind.imp (x.up.mem s)).all.congr (fun W v => W.least (v (.inr 0)))
end DF

namespace DP

variable {m k c S : Fn.{u} I}

theorem legal (hm : DF m) (hk : DF k) (hx : DF c) :
    DP (I := I) (fun W v => W.legal (m W v) (k W v) (c W v)) := by
  have i := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (((i.mem hm.up).and (hx.up.eq ((DF.num 0).pair i))).or
    ((i.mem hk.up).and (hx.up.eq ((DF.num 1).pair i)))).ex

theorem step (hm : DF m) (hs : DF S) (hk : DF k) (hc : DF c) :
    DP (I := I) (fun W v => W.step (m W v) (S W v) (k W v) (c W v)) := by
  have a := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have b := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have t (n : ℕ) := DF.num.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) n
  have r := hc.up.up
  have j := hk.up.up
  have l := legal hm.up.up j a
  have z := r.eq ((t 0).node (t 0) (t 0))
  have e := ((r.eq ((t 1).node a b)).or (r.eq ((t 2).node a b))).and
    (l.and (legal hm.up.up j b))
  have p := (r.eq ((t 3).node a a)).and l
  have q := (r.eq ((t 4).node a b)).and (((j.pair a).mem hs.up.up).and
    ((j.pair b).mem hs.up.up))
  have u := (r.eq ((t 5).node ((t 1).pair j) b)).and (((j.ins j).pair b).mem hs.up.up)
  exact (z.or (e.or (p.or (q.or u)))).ex.ex

theorem accepted (hm : DF m) (hk : DF k) (hc : DF c) :
    DP (I := I) (fun W v => W.accepted (m W v) (k W v) (c W v)) := by
  have s := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have j := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have z := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have h := (((j.pair z).mem s.up.up).imp (step hm.up.up.up s.up.up j z)).all.all
  exact (h.and ((hk.up.pair hc.up).mem s)).ex

end DP

/-- Require actual finite widths even for a code having no variable occurrences. -/
theorem syntax_def : DP.{u} (I := Fin 3) (fun W v =>
    (v 0).val ∈ (ω : Ordinal).toZFSet ∧ (v 1).val ∈ (ω : Ordinal).toZFSet ∧
    W.accepted (v 0).val (v 1).val (v 2).val) :=
  ((DF.var 0).mem DF.omega).and (((DF.var 1).mem DF.omega).and
    (DP.accepted (DF.var 0) (DF.var 1) (DF.var 2)))

def syntaxTest : language.Formula (Fin 3) := syntax_def.{u}.choose

theorem syntaxTest_iff (W : World.{u}) (m k : ℕ) (c : W.X) :
    syntaxTest.{u}.Realize ![(⟨_,W.num m⟩ : W.X),⟨_,W.num k⟩,c] ↔
      ∃! φ : language.BoundedFormula (Fin m) k, syntaxCode φ = c.val :=
  (syntax_def.{u}.choose_spec W ![⟨_,W.num m⟩,⟨_,W.num k⟩,c]).trans
    ((and_iff_right (numeral_mem_omega m)).trans
      ((and_iff_right (numeral_mem_omega k)).trans W.accepted_iff))

theorem syntaxTest_full_iff (W : World.{u}) (a b c : W.X) :
    syntaxTest.{u}.Realize ![a,b,c] ↔
      ∃ m k : ℕ, a.val = numeral m ∧ b.val = numeral k ∧
        ∃! φ : language.BoundedFormula (Fin m) k, syntaxCode φ = c.val := by
  refine (syntax_def.{u}.choose_spec W ![a,b,c]).trans ?_
  change (a.val ∈ (ω : Ordinal).toZFSet ∧ b.val ∈ (ω : Ordinal).toZFSet ∧
    W.accepted a.val b.val c.val) ↔ _
  constructor
  · rintro ⟨ha,hb,h⟩
    obtain ⟨m,hm⟩ := mem_ω.mp ha
    obtain ⟨k,hk⟩ := mem_ω.mp hb
    rw [hm,hk] at h
    exact ⟨m,k,hm,hk,W.accepted_iff.mp h⟩
  · rintro ⟨m,k,hm,hk,h⟩
    rw [hm,hk]
    exact ⟨numeral_mem_omega _,numeral_mem_omega _,W.accepted_iff.mpr h⟩

namespace DP
variable {D A z R T m k b x y e : Fn.{u} I}

/-- Interpret the six public clauses over X. The tags are fixed numerals. -/
theorem clause
    (hD : DF D) (hA : DF A) (hR : DF R) (hT : DF T)
    (hm : DF m) (hk : DF k) (hb : DF b) (hx : DF x) (hy : DF y) (he : DF e) :
    DP (I := I) (fun W v => Inside.clause W.X (D W v) (A W v) (R W v) (T W v) tags
      (m W v) (k W v) (b W v) (x W v) (y W v) (e W v)) := by
  have ht (i : Fin 6) := DF.num.{u} (I := I) i.val
  have hz := (hm.key hk (hb.node hx hy) he).mem hT
  have hl := hm.key hk hx he
  have hr := hm.key hk hy he
  have hw := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have hv := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have px := hx.up.pair hw
  have readX := px.mem he.up
  have readY := (hy.up.pair hw).mem he.up
  have hc := hm.up.key (hk.up.ins hk.up) hy.up (px.ins he.up)
  have dom := hw.mem hD.up
  have c₀ := (hb.eq (ht 0)).and hz.neg
  have c₁ := (hb.eq (ht 1)).and (hz.iff (readX.and readY).ex)
  have c₂ := (hb.eq (ht 2)).and (hz.iff
    ((px.up.mem he.up.up).and (((hy.up.up.pair hv).mem he.up.up).and
      (hw.up.mem hv))).ex.ex)
  have c₃ := (hb.eq (ht 3)).and (hz.iff (readX.and (hw.mem hA.up)).ex)
  have c₄ := (hb.eq (ht 4)).and ((hl.mem hR).and ((hr.mem hR).and
    (hz.iff ((hl.mem hT).imp (hr.mem hT)))))
  have c₅ := (hb.eq (ht 5)).and ((dom.imp (hc.mem hR.up)).all.and
    (hz.iff (dom.imp (hc.mem hT.up)).all))
  exact c₀.or (c₁.or (c₂.or (c₃.or (c₄.or c₅))))

theorem rules (hD : DF D) (hA : DF A) (hR : DF R) (hT : DF T) :
    DP (I := I) (fun W v => Rules W.X (D W v) (A W v) (R W v) (T W v) tags) := by
  let ρ : I → I ⊕ Fin 6 := Sum.inl
  have a (i : Fin 6) := DF.var.{u} (I := I ⊕ Fin 6) (.inr i)
  have hc := clause (hD.re ρ) (hA.re ρ) (hR.re ρ) (hT.re ρ)
    (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
  have hz := ((a 0).key (a 1) ((a 2).node (a 3) (a 4)) (a 5)).mem (hR.re ρ)
  apply (hz.imp hc).alls.congr
  intro W v
  exact ⟨fun h m k b x y e => h ![m,k,b,x,y,e],
    fun h w => h (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)⟩

theorem valid (hd : DF D) (hz : DF z) :
    DP (I := I) (fun W v => ValidAt W.X (D W v) W.A (z W v) tags) := by
  have r := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have t := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((rules hd.up.up DF.pred r t).and
    ((hz.up.up.mem r).and (hz.up.up.mem t))).ex.ex

end DP

namespace World
variable (W : World.{u}) {d e a : ZFSet.{u}} {n m k : ℕ}

/-- A literal range produced by the checked Replacement schema. -/
theorem image (hd : d ∈ W.X) (F : ZFSet.{u} → ZFSet.{u})
    (hf : ∀ x ∈ W.X, F x ∈ W.X) {P : Pr.{u} (Fin (n+2))} (hp : DP P)
    (p : Fin n → ↥W.X)
    (spec : ∀ y x : W.X, P W (Fin.cons y (Fin.cons x p)) ↔ y.val = F x.val) :
    ZFSet.range (fun x : d => F x.val) ∈ W.X := by
  obtain ⟨φ,hφ⟩ := hp
  have test (y x : W.X) : φ.Realize (Fin.cons y (Fin.cons x p)) ↔ y.val = F x.val :=
    (hφ W _).trans (spec y x)
  have ht (x : W.X) (_ : x.val ∈ d) : ∃! y : W.X, φ.Realize (Fin.cons y (Fin.cons x p)) :=
    ⟨⟨_,hf _ x.property⟩,(test _ _).mpr rfl,fun y h => Subtype.ext ((test _ _).mp h)⟩
  obtain ⟨s,hs⟩ := W.H.functional_replacement W.inc W.good W.bound W.small ⟨d,hd⟩ p φ ht
  suffices s.val = ZFSet.range (fun x : d => F x.val) from this ▸ s.property
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_range]
  constructor
  · intro hz
    obtain ⟨x,hx,t⟩ := (hs ⟨_,W.tr.mem_trans hz s.property⟩).mp hz
    exact ⟨⟨_,hx⟩,((test _ x).mp t).symm⟩
  · rintro ⟨x,rfl⟩
    have hx := W.tr.mem_trans x.property hd
    exact (hs ⟨_,hf _ hx⟩).mpr ⟨⟨_,hx⟩,x.property,(test _ _).mpr rfl⟩

/-- Binary images by two applications of Replacement, followed by union. -/
theorem cross (hd : d ∈ W.X) (he : e ∈ W.X) (ha : a ∈ W.X)
    (F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (defF : ∀ {J : Type} {x y t : Fn.{u} J}, DF x → DF y → DF t →
      DF (I := J) (fun U v => F (x U v) (y U v) (t U v))) :
    ∃ b ∈ W.X, ∀ z, z ∈ b ↔ ∃ x ∈ d, ∃ y ∈ e, z = F x y a := by
  let g (x : ZFSet.{u}) := ZFSet.range (fun y : e => F x y.val a)
  have vg (x : ZFSet.{u}) (hx : x ∈ W.X) : g x ∈ W.X := by
    have q (i : Fin 4) := DF.var.{u} i
    have fg := defF (q 2) (q 1) (q 3)
    refine W.image he (fun y => F x y a) ?_ ((q 0).eq fg) (n := 2)
      ![⟨x,hx⟩,⟨a,ha⟩] (fun _ _ => Iff.rfl)
    intro y hy
    exact fg.1 W ![⟨x,hx⟩,⟨y,hy⟩,⟨x,hx⟩,⟨a,ha⟩]
  have q (i : Fin 4) := DF.var.{u} i
  have z := DF.var.{u} (I := Fin 4 ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := (Fin 4 ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have t := (z.mem (q 0).up).iff (((y.mem (q 2).up.up).and
    (z.up.eq (defF (q 1).up.up y (q 3).up.up))).ex)
  have gg := W.image hd g vg t.all (n := 2) ![⟨e,he⟩,⟨a,ha⟩] (by
    intro b x
    change (∀ z : W.X, z.val ∈ b.val ↔ ∃ y : W.X, y.val ∈ e ∧
      z.val = F x.val y.val a) ↔ b.val = g x.val
    have eq (z : ZFSet.{u}) :
        z ∈ g x.val ↔ ∃ y : W.X, y.val ∈ e ∧ z = F x.val y.val a := by
      unfold g
      rw [ZFSet.mem_range]
      exact ⟨fun ⟨j,h⟩ => ⟨⟨_,W.tr.mem_trans j.property he⟩,j.property,h.symm⟩,
        fun ⟨j,hj,h⟩ => ⟨⟨_,hj⟩,h.symm⟩⟩
    constructor
    · intro h
      apply ZFSet.ext
      intro r
      exact ⟨fun hr => (eq r).mpr ((h ⟨_,W.tr.mem_trans hr b.property⟩).mp hr),
        fun hr => (h ⟨_,W.tr.mem_trans hr (vg _ x.property)⟩).mpr ((eq r).mp hr)⟩
    · intro h z
      rw [h,eq])
  refine ⟨_, W.big gg, fun z => ?_⟩
  simp only [ZFSet.mem_sUnion,ZFSet.mem_range,g]
  constructor
  · rintro ⟨b,⟨x,rfl⟩,hy⟩
    obtain ⟨y,hy⟩ := ZFSet.mem_range.mp hy
    exact ⟨_,x.property,_,y.property,hy.symm⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,⟨⟨_,hx⟩,rfl⟩,ZFSet.mem_range.mpr ⟨⟨_,hy⟩,rfl⟩⟩

theorem product (hd : d ∈ W.X) (he : e ∈ W.X) : ZFSet.prod d e ∈ W.X := by
  obtain ⟨b,hb,t⟩ := W.cross hd he W.empty (fun x y _ => ZFSet.pair x y)
    (fun h g _ => h.pair g)
  have eq : b = ZFSet.prod d e := ZFSet.ext fun z => (t z).trans ZFSet.mem_prod.symm
  exact eq ▸ hb

theorem extend (he : e ∈ W.X) (hd : d ∈ W.X) (ha : a ∈ W.X) :
    ∃ b ∈ W.X, ∀ z, z ∈ b ↔ ∃ x ∈ e, ∃ y ∈ d, z = insert (ZFSet.pair a y) x :=
  W.cross he hd ha (fun x y t => insert (ZFSet.pair t y) x)
    (fun hx hy ht => (ht.pair hy).ins hx)

theorem env_free (v : Fin m → ↥d) (w : Fin k → ↥d) (x : d) :
    env (Fin.snoc v x) w = insert (ZFSet.pair (freeKey m) x.val) (env v w) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_insert_iff]
  constructor
  · intro hz
    obtain ⟨i,rfl⟩ := mem_graph.mp hz
    cases i with
    | inr i => exact .inr (mem_graph.mpr ⟨.inr i,rfl⟩)
    | inl i =>
      cases i using Fin.lastCases with
      | last => left; simp only [Sum.elim_inl,Fin.snoc_last]; rfl
      | cast i =>
        right
        exact mem_graph.mpr ⟨.inl i,by simp only [Sum.elim_inl,Fin.snoc_castSucc]; rfl⟩
  · rintro (rfl|hz)
    · exact mem_graph.mpr ⟨.inl (Fin.last m),by simp only [Sum.elim_inl,Fin.snoc_last]; rfl⟩
    · obtain ⟨i,rfl⟩ := mem_graph.mp hz
      cases i with
      | inr i => exact mem_graph.mpr ⟨.inr i,rfl⟩
      | inl i => exact mem_graph.mpr ⟨.inl i.castSucc,by
          simp only [Sum.elim_inl,Fin.snoc_castSucc]; rfl⟩

theorem env_empty (v w : Fin 0 → ↥d) : env v w = ∅ := by
  apply ZFSet.ext
  intro z
  rw [env,mem_graph]
  simp

theorem unsnoc {M : Type*} (v : Fin (m+1) → M) :
    ∃ (w : Fin m → M) (x : M), v = Fin.snoc w x := by
  refine ⟨fun i => v i.castSucc, v (Fin.last m), ?_⟩
  funext i
  cases i using Fin.lastCases <;> simp

/-- The exact environment graphs, including the unique empty graph.
No default point of d is used in either successor step. -/
theorem valuations (hd : d ∈ W.X) (m k : ℕ) :
    ∃ b ∈ W.X, ∀ z, z ∈ b ↔ ∃ (v : Fin m → ↥d) (w : Fin k → ↥d), z = env v w := by
  induction k with
  | zero =>
    induction m with
    | zero =>
      refine ⟨_,W.singleton W.empty,fun z => ?_⟩
      rw [ZFSet.mem_singleton]
      exact ⟨fun h => ⟨Fin.elim0, Fin.elim0, h.trans (env_empty _ _).symm⟩,
        fun ⟨v,w,h⟩ => h.trans (env_empty v w)⟩
    | succ m ih =>
      obtain ⟨b,hb,t⟩ := ih
      obtain ⟨c,hc,s⟩ := W.extend hb hd (show freeKey m ∈ W.X from W.pair (W.num 0) (W.num m))
      refine ⟨c,hc,fun z => (s z).trans ?_⟩
      constructor
      · rintro ⟨a,ha,x,hx,rfl⟩
        obtain ⟨v,w,rfl⟩ := (t a).mp ha
        exact ⟨Fin.snoc v ⟨x,hx⟩,w,(env_free v w ⟨x,hx⟩).symm⟩
      · rintro ⟨v,w,rfl⟩
        obtain ⟨p,x,rfl⟩ := unsnoc v
        exact ⟨_,(t _).mpr ⟨p,w,rfl⟩,_,x.property,env_free p w x⟩
  | succ k ih =>
    obtain ⟨b,hb,t⟩ := ih
    obtain ⟨c,hc,s⟩ := W.extend hb hd (show boundKey k ∈ W.X from W.pair (W.num 1) (W.num k))
    refine ⟨c,hc,fun z => (s z).trans ?_⟩
    constructor
    · rintro ⟨a,ha,x,hx,rfl⟩
      obtain ⟨v,w,rfl⟩ := (t a).mp ha
      exact ⟨v,Fin.snoc w ⟨x,hx⟩,(env_snoc v w ⟨x,hx⟩).symm⟩
    · rintro ⟨v,w,rfl⟩
      obtain ⟨p,x,rfl⟩ := unsnoc w
      exact ⟨_,(t _).mpr ⟨v,p,rfl⟩,_,x.property,env_snoc v p x⟩

theorem env_mem (hd : d ∈ W.X) (v : Fin m → ↥d) (w : Fin k → ↥d) : env v w ∈ W.X := by
  obtain ⟨b,hb,s⟩ := W.valuations hd m k
  exact W.tr.mem_trans ((s _).mpr ⟨v,w,rfl⟩) hb

theorem block (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k) :
    ∃ b ∈ W.X, ∀ z, z ∈ b ↔ ∃ (v : Fin m → ↥d) (w : Fin k → ↥d), z = row φ v w := by
  obtain ⟨b,hb,s⟩ := W.valuations hd m k
  have q (i : Fin 3) := DF.var.{u} i
  have t := (q 0).eq ((DF.num m).key (DF.num k) (q 2) (q 1))
  have h := W.image hb (fun e => key (numeral m) (numeral k) (syntaxCode φ) e)
    (fun _ he => W.pair (W.pair (W.num _) (W.num _)) (W.pair (W.code_mem φ) he))
    t (n := 1) (fun _ => ⟨_,W.code_mem φ⟩) (fun _ _ => Iff.rfl)
  refine ⟨_,h,fun z => ZFSet.mem_range.trans ?_⟩
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨v,w,he⟩ := (s _).mp a.property
    exact ⟨v,w,by rw [he]; rfl⟩
  · rintro ⟨v,w,rfl⟩
    exact ⟨⟨_,(s _).mpr ⟨v,w,rfl⟩⟩,rfl⟩

/-- Only the two recursive constructors impose extra domain obligations. -/
def needs (d R z : ZFSet.{u}) : Prop :=
  (∀ m k x y e, z = key m k (node (numeral 4) x y) e →
    key m k x e ∈ R ∧ key m k y e ∈ R) ∧
  (∀ m k x y e, z = key m k (node (numeral 5) x y) e →
    ∀ w ∈ d, key m (insert k k) y (insert (ZFSet.pair x w) e) ∈ R)

structure Domain (d R : ZFSet.{u}) : Prop where
  genuine : R ⊆ Rows d
  down : ∀ z ∈ R, needs d R z

variable {R S z : ZFSet.{u}}

theorem needs_mono (h : needs d R z) (sub : R ⊆ S) : needs d S z :=
  ⟨fun _ _ _ _ _ e => ⟨sub (h.1 _ _ _ _ _ e).1, sub (h.1 _ _ _ _ _ e).2⟩,
    fun _ _ _ _ _ e _ hx => sub (h.2 _ _ _ _ _ e _ hx)⟩

theorem domain_join (h : Domain d R) (g : Domain d S) : Domain d (R ∪ S) := by
  constructor
  · exact fun _ hz => (ZFSet.mem_union.mp hz).elim (fun h' => h.genuine h') (fun h' => g.genuine h')
  · intro a ha
    rcases ZFSet.mem_union.mp ha with r|s
    · exact needs_mono (h.down _ r) fun _ hx => ZFSet.mem_union.mpr (.inl hx)
    · exact needs_mono (g.down _ s) fun _ hx => ZFSet.mem_union.mpr (.inr hx)

theorem domain_add (h : Domain d R) (hz : z ∈ Rows d) (hn : needs d R z) :
    Domain d (insert z R) := by
  constructor
  · intro a ha
    rcases ZFSet.mem_insert_iff.mp ha with rfl|r
    · exact hz
    · exact h.genuine r
  · intro a ha
    apply needs_mono (R := R) _ (fun _ hx => ZFSet.mem_insert_iff.mpr (.inr hx))
    rcases ZFSet.mem_insert_iff.mp ha with rfl|r
    · exact hn
    · exact h.down _ r

/-- An external specification of the restriction. Its membership in X
will be proved via the internal rule test, never by taking a power set. -/
def part (d R : ZFSet.{u}) := ZFSet.sep (fun z => z ∈ TrueRows W.A d) R

theorem mem_part : z ∈ W.part d R ↔ z ∈ R ∧ z ∈ TrueRows W.A d := ZFSet.mem_sep

theorem restricted_rules (hd : d ∈ W.X) (h : Domain d R) :
    Rules W.X d W.A R (W.part d R) tags := by
  intro m k b x y e hz
  have can := canonical_rules W.tr hd W.A m k b x y e (h.genuine hz)
  have down := h.down _ hz
  have root := (W.mem_part (d := d) (R := R) (z :=
    key m.val k.val (node b.val x.val y.val) e.val)).trans (and_iff_right hz)
  unfold clause at can ⊢
  dsimp only at can ⊢
  rw [root]
  rcases can with h0|h1|h2|h3|⟨hb,_,_,t⟩|⟨hb,_,t⟩
  · exact .inl h0
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inl h2))
  · exact .inr (.inr (.inr (.inl h3)))
  · have sub := down.1 m.val k.val x.val y.val e.val (by rw [hb]; rfl)
    refine .inr (.inr (.inr (.inr (.inl ⟨hb,sub.1,sub.2,?_⟩))))
    rw [W.mem_part,W.mem_part,and_iff_right sub.1,and_iff_right sub.2]
    exact t
  · have sub := down.2 m.val k.val x.val y.val e.val (by rw [hb]; rfl)
    refine .inr (.inr (.inr (.inr (.inr ⟨hb,fun w hw => sub _ hw, t.trans ?_⟩))))
    exact forall_congr' fun w => forall_congr' fun hw =>
      ((W.mem_part).trans (and_iff_right (sub w.val hw))).symm

theorem sound (hd : d ∈ W.X) (hz : z ∈ Rows d) (h : ValidAt W.X d W.A z tags) :
    z ∈ TrueRows W.A d := by
  obtain ⟨R,T,hr,hz',ht⟩ := h
  obtain ⟨_,m,k,φ,v,w,rfl⟩ := ZFSet.mem_sep.mp hz
  exact (row_true φ v w W.A).mpr ((rules_agree W.tr hd R.property hr φ v w hz').mp ht)

/-- For a new true row whose children are already covered, one insertion
in each of the two old tables certifies its truth. -/
theorem extend_true (hd : d ∈ W.X) (hr : R ∈ W.X) (ht : W.part d R ∈ W.X)
    (h : Domain d R) (hm : z ∈ W.X) (hz : z ∈ Rows d) (hn : needs d R z)
    (trueZ : z ∈ TrueRows W.A d) : ValidAt W.X d W.A z tags := by
  have eq : W.part d (insert z R) = insert z (W.part d R) := by
    apply ZFSet.ext
    intro x
    rw [W.mem_part,ZFSet.mem_insert_iff,ZFSet.mem_insert_iff,W.mem_part]
    constructor
    · rintro ⟨h1|h1,h2⟩
      · exact .inl h1
      · exact .inr ⟨h1,h2⟩
    · rintro (rfl|⟨h1,h2⟩)
      · exact ⟨.inl rfl,trueZ⟩
      · exact ⟨.inr h1,h2⟩
  have hp : W.part d (insert z R) ∈ W.X := eq.symm ▸ W.ins hm ht
  have e : z ∈ insert z R := ZFSet.mem_insert_iff.mpr (.inl rfl)
  exact ⟨⟨_,W.ins hm hr⟩,⟨_,hp⟩,W.restricted_rules hd (domain_add h hz hn),
    e,W.mem_part.mpr ⟨e,trueZ⟩⟩

/-- A single Separation instance reads certificates inside X, including
both old and newly justified rows. -/
theorem add_block (hd : d ∈ W.X) (hr : R ∈ W.X) (ht : W.part d R ∈ W.X)
    (h : Domain d R) (hs : S ∈ W.X) (gen : S ⊆ Rows d)
    (step : ∀ z ∈ S, needs d R z) : Domain d (R ∪ S) ∧ W.part d (R ∪ S) ∈ W.X := by
  have dom : Domain d (R ∪ S) := by
    refine ⟨fun _ hz => (ZFSet.mem_union.mp hz).elim (fun r => h.genuine r) (fun s => gen s),?_⟩
    intro z hz
    apply needs_mono (R := R) _ (fun _ hx => ZFSet.mem_union.mpr (.inl hx))
    exact (ZFSet.mem_union.mp hz).elim (h.down z) (step z)
  refine ⟨dom,?_⟩
  have hu := W.join hr hs
  obtain ⟨φ,t⟩ := DP.valid (DF.var.{u} (I := Fin 2) 1) (DF.var 0)
  obtain ⟨s,form⟩ := W.H.separation W.inc W.good W.bound W.small ⟨_,hu⟩
    (m := 1) (fun _ => ⟨_,hd⟩) φ
  have spec (x : W.X) : x.val ∈ s.val ↔
      x.val ∈ R ∪ S ∧ ValidAt W.X d W.A x.val tags :=
    (form x).trans (and_congr_right fun _ => t W (Fin.cons x (fun _ => ⟨_,hd⟩)))
  suffices s.val = W.part d (R ∪ S) from this ▸ s.property
  apply ZFSet.ext
  intro z
  rw [W.mem_part]
  constructor
  · intro hz
    obtain ⟨m,v⟩ := (spec ⟨_,W.tr.mem_trans hz s.property⟩).mp hz
    exact ⟨m,W.sound hd (dom.genuine m) v⟩
  · rintro ⟨m,v⟩
    have hw := W.tr.mem_trans m hu
    apply (spec ⟨_,hw⟩).mpr
    refine ⟨m,?_⟩
    rcases ZFSet.mem_union.mp m with r|b
    · exact ⟨⟨_,hr⟩,⟨_,ht⟩,W.restricted_rules hd h,r,W.mem_part.mpr ⟨r,v⟩⟩
    · exact W.extend_true hd hr ht h hw (gen b) (step z b) v

theorem part_join (hd : W.part d R ∈ W.X) (he : W.part d S ∈ W.X) :
    W.part d (R ∪ S) ∈ W.X := by
  have eq : W.part d (R ∪ S) = W.part d R ∪ W.part d S := by
    apply ZFSet.ext
    intro a
    simp only [mem_part,ZFSet.mem_union,or_and_right]
  exact eq.symm ▸ W.join hd he

def covers (d R : ZFSet.{u}) (φ : language.BoundedFormula (Fin m) k) : Prop :=
  ∀ (v : Fin m → ↥d) (w : Fin k → ↥d), row φ v w ∈ R

/-- The finite construction contains the entire block for each subformula.
All its rows, including repeated subexpressions, have canonical truth. -/
theorem tables (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k) :
    ∃ R ∈ W.X, W.part d R ∈ W.X ∧ Domain d R ∧ covers d R φ := by
  have base : Domain d ∅ := by constructor <;> intros <;> simp_all
  have p0 : W.part d ∅ ∈ W.X := by
    have h : W.part d ∅ = ∅ := ZFSet.ext fun _ => by simp [mem_part]
    exact h.symm ▸ W.empty
  have appendBlock {j : ℕ} (ψ : language.BoundedFormula (Fin m) j)
      {Q : ZFSet.{u}} (hq : Q ∈ W.X) (tq : W.part d Q ∈ W.X) (dq : Domain d Q)
      (deps : ∀ (v : Fin m → ↥d) (w : Fin j → ↥d), needs d Q (row ψ v w)) :
      ∃ R ∈ W.X, W.part d R ∈ W.X ∧ Domain d R ∧ covers d R ψ := by
    obtain ⟨S,hs,s⟩ := W.block hd ψ
    have gen : S ⊆ Rows d := by
      intro z hz
      obtain ⟨v,w,rfl⟩ := (s z).mp hz
      exact row_valid ψ v w
    obtain ⟨e,p⟩ := W.add_block hd hq tq dq hs gen (by
      intro z hz
      obtain ⟨v,w,rfl⟩ := (s z).mp hz
      exact deps v w)
    exact ⟨_,W.join hq hs,p,e,fun v w => ZFSet.mem_union.mpr (.inr ((s _).mpr ⟨v,w,rfl⟩))⟩
  induction φ with
  | falsum =>
    apply appendBlock _ W.empty p0 base
    simp [needs,row,key,syntaxCode,node,num_eq]
  | equal t r =>
    apply appendBlock _ W.empty p0 base
    simp [needs,row,key,syntaxCode,node,num_eq]
  | rel r t =>
    apply appendBlock _ W.empty p0 base
    cases r <;> simp [needs,row,key,syntaxCode,node,num_eq]
  | imp f g ih jh =>
    obtain ⟨R,hr,tr,dr,c⟩ := ih
    obtain ⟨S,hs,ts,ds,l⟩ := jh
    apply appendBlock _ (W.join hr hs) (W.part_join tr ts) (domain_join dr ds)
    intro v w
    constructor
    · intro u j x y e h
      simp [row,syntaxCode,key,node] at h
      obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩ := h
      exact ⟨ZFSet.mem_union.mpr (.inl (c v w)),ZFSet.mem_union.mpr (.inr (l v w))⟩
    · intro u j x y e h
      simp [row,syntaxCode,key,node,num_eq] at h
  | @all k f ih =>
    obtain ⟨R,hr,tr,dr,c⟩ := ih
    apply appendBlock _ hr tr dr
    intro v w
    constructor
    · intro u j x y e h
      simp [row,syntaxCode,key,node,num_eq] at h
    · intro u j x y e h z hz
      simp [row,syntaxCode,key,node] at h
      obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩ := h
      have q := c v (Fin.snoc w ⟨z,hz⟩)
      rw [row,env_snoc,next_num] at q
      exact q

theorem certificates (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k) :
    ∃ R T : W.X, Rules W.X d W.A R.val T.val tags ∧ covers d R.val φ ∧
      ∀ (v : Fin m → ↥d) (w : Fin k → ↥d), row φ v w ∈ T.val ↔
        @BoundedFormula.Realize language _ (structureOn W.A d) _ _ φ v w := by
  obtain ⟨R,hr,ht,h,c⟩ := W.tables hd φ
  exact ⟨⟨_,hr⟩,⟨_,ht⟩,W.restricted_rules hd h,c,
    fun v w => rules_agree W.tr hd hr (W.restricted_rules hd h) φ v w (c v w)⟩

theorem true_iff (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k)
    (v : Fin m → ↥d) (w : Fin k → ↥d) :
    ValidAt W.X d W.A (row φ v w) tags ↔
      @BoundedFormula.Realize language _ (structureOn W.A d) _ _ φ v w := by
  constructor
  · rintro ⟨R,T,h,r,t⟩
    exact (rules_agree W.tr hd R.property h φ v w r).mp t
  · intro t
    obtain ⟨R,T,h,r,q⟩ := W.certificates hd φ
    exact ⟨R,T,h,r v w,(q v w).mpr t⟩

theorem truth_unique (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k)
    (v : Fin m → ↥d) (w : Fin k → ↥d) (R T R' T' : W.X)
    (h : Rules W.X d W.A R.val T.val tags) (h' : Rules W.X d W.A R'.val T'.val tags)
    (r : row φ v w ∈ R.val) (r' : row φ v w ∈ R'.val) :
    row φ v w ∈ T.val ↔ row φ v w ∈ T'.val :=
  (rules_agree W.tr hd R.property h φ v w r).trans
    (rules_agree W.tr hd R'.property h' φ v w r').symm

end World

/-- The rule test on a known genuine row. Use checkedSat for arbitrary inputs. -/
def sat : language.Formula (Fin 2) :=
  (DP.valid (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose

theorem sat_iff (W : World.{u}) (D z : W.X) {m k : ℕ}
    (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥D.val) (w : Fin k → ↥D.val)
    (hz : z.val = row φ v w) :
    sat.{u}.Realize ![D,z] ↔
      @BoundedFormula.Realize language _ (structureOn W.A D.val) _ _ φ v w := by
  have t : sat.{u}.Realize ![D,z] ↔ ValidAt W.X D.val W.A z.val tags :=
    (DP.valid (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose_spec W ![D,z]
  exact t.trans (hz.symm ▸ W.true_iff D.property φ v w)

/- Finite graph certificates, with separate tags for bound and free slots.
For Def the free parameter keys start at one, reserving zero for the input. -/

def addr (t : ℕ) (i : ZFSet.{u}) := ZFSet.pair (numeral t) i
def tailAddr (i : ZFSet.{u}) := addr 0 (insert i i)

def tuple {d : ZFSet.{u}} {n : ℕ} (b : ZFSet.{u} → ZFSet.{u}) (v : Fin n → ↥d) :=
  graph (fun i : Fin n => b (numeral i.val)) (fun i => (v i).val)

def indices (b : ZFSet.{u} → ZFSet.{u}) : Prop :=
  Function.Injective (fun i : ℕ => b (numeral i))

theorem addr_inj (t : ℕ) : indices.{u} (addr t) := by
  intro i j h
  exact numeral_injective (ZFSet.pair_inj.mp h).2

theorem tail_inj : indices.{u} tailAddr := by
  intro i j h
  have e := (ZFSet.pair_inj.mp h).2
  rw [← next_num, ← next_num] at e
  exact Nat.succ.inj (numeral_injective e)

namespace World
variable (W : World.{u}) {n m k : ℕ} {d z e : ZFSet.{u}}

theorem finite_graph (f : Fin n → ZFSet.{u}) (h : ∀ i, f i ∈ W.X) :
    ZFSet.range f ∈ W.X := by
  induction n with
  | zero =>
    have t : ZFSet.range f = ∅ := ZFSet.ext fun _ => by simp [ZFSet.mem_range]
    exact t.symm ▸ W.empty
  | succ n ih =>
    have t : ZFSet.range f = insert (f (Fin.last n)) (ZFSet.range fun j : Fin n => f j.castSucc) := by
      apply ZFSet.ext
      intro y
      rw [ZFSet.mem_insert_iff,ZFSet.mem_range,ZFSet.mem_range]
      constructor
      · rintro ⟨j,rfl⟩
        cases j using Fin.lastCases with
        | last => exact .inl rfl
        | cast j => exact .inr ⟨j,rfl⟩
      · rintro (rfl|⟨j,rfl⟩)
        · exact ⟨_,rfl⟩
        · exact ⟨_,rfl⟩
    rw [t]
    exact W.ins (h _) (ih _ fun _ => h _)

theorem tuple_mem (hd : d ∈ W.X) (b : ZFSet.{u} → ZFSet.{u})
    (hb : ∀ i : ℕ, b (numeral i) ∈ W.X) (v : Fin n → ↥d) : tuple b v ∈ W.X :=
  W.finite_graph _ fun j => W.pair (hb j.val) (W.tr.mem_trans (v j).property hd)

def isTuple (b : ZFSet.{u} → ZFSet.{u}) (d n e : ZFSet.{u}) : Prop :=
  (∀ i : W.X, i.val ∈ n → ∃ x : W.X, x.val ∈ d ∧
    ∀ y : W.X, ZFSet.pair (b i.val) y.val ∈ e ↔ x.val = y.val) ∧
  ∀ r : W.X, r.val ∈ e → ∃ i x : W.X, i.val ∈ n ∧ x.val ∈ d ∧ r.val = ZFSet.pair (b i.val) x.val

theorem tuple_iff (hd : d ∈ W.X) (he : e ∈ W.X) {b : ZFSet.{u} → ZFSet.{u}} (hb : indices b) :
    W.isTuple b d (numeral n) e ↔ ∃ v : Fin n → ↥d, e = tuple b v := by
  constructor
  · intro h
    choose x hx ht using fun j : Fin n =>
      h.1 ⟨_,W.num j.val⟩ (mem_nat.mpr ⟨j,rfl⟩)
    refine ⟨fun j => ⟨_,hx j⟩,?_⟩
    apply ZFSet.ext
    intro t
    rw [tuple,mem_graph]
    constructor
    · intro hte
      obtain ⟨i,y,hi,_,eq⟩ := h.2 ⟨_,W.tr.mem_trans hte he⟩ hte
      obtain ⟨j,hj⟩ := mem_nat.mp hi
      change t = ZFSet.pair (b i.val) y.val at eq
      rw [hj] at eq
      have hy := (ht j y).mp (eq ▸ hte)
      exact ⟨j,by change ZFSet.pair (b (numeral j.val)) (x j).val = t; rw [hy,eq]⟩
    · rintro ⟨j,rfl⟩
      exact (ht j (x j)).mpr rfl
  · rintro ⟨v,rfl⟩
    have inj : Function.Injective (fun i : Fin n => b (numeral i.val)) :=
      fun _ _ h => Fin.ext (hb h)
    constructor
    · intro i hi
      obtain ⟨j,hj⟩ := mem_nat.mp hi
      refine ⟨⟨_,W.tr.mem_trans (v j).property hd⟩,(v j).property,fun y => ?_⟩
      rw [hj]
      exact graph_read inj (fun a => (v a).val) j y.val
    · intro r hr
      obtain ⟨j,hj⟩ := mem_graph.mp hr
      exact ⟨⟨_,W.num j.val⟩,⟨_,W.tr.mem_trans (v j).property hd⟩,mem_nat.mpr ⟨j,rfl⟩,
        (v j).property,hj.symm⟩

theorem split_env (v : Fin m → ↥d) (w : Fin k → ↥d) :
    env v w = tuple (addr 0) v ∪ tuple (addr 1) w := by
  apply ZFSet.ext
  intro z
  simp only [env,tuple,mem_graph,ZFSet.mem_union]
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl j => exact .inl ⟨j,rfl⟩
    | inr j => exact .inr ⟨j,rfl⟩
  · rintro (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨.inl j,rfl⟩
    · exact ⟨.inr j,rfl⟩

theorem cons_env (x : d) (p : Fin n → ↥d) :
    env (Fin.cons x p) (Fin.elim0 : Fin 0 → ↥d) =
      insert (ZFSet.pair (freeKey 0) x.val) (tuple tailAddr p) := by
  apply ZFSet.ext
  intro z
  simp only [env,tuple,mem_graph,ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inr j => exact Fin.elim0 j
    | inl j =>
      cases j using Fin.cases with
      | zero => exact .inl rfl
      | succ j => exact .inr ⟨j,by
          simp only [Sum.elim_inl,Fin.cons_succ,slot,freeKey,Fin.val_succ,next_num]; rfl⟩
  · rintro (rfl|⟨j,rfl⟩)
    · exact ⟨.inl 0,rfl⟩
    · exact ⟨.inl j.succ,by
        simp only [Sum.elim_inl,Fin.cons_succ,slot,freeKey,Fin.val_succ,next_num]; rfl⟩

def isEnv (d m k e : ZFSet.{u}) : Prop :=
  ∃ r s : W.X, W.isTuple (addr 0) d m r.val ∧ W.isTuple (addr 1) d k s.val ∧
    ∀ z : W.X, z.val ∈ e ↔ z.val ∈ r.val ∨ z.val ∈ s.val

theorem env_iff (hd : d ∈ W.X) (he : e ∈ W.X) :
    W.isEnv d (numeral m) (numeral k) e ↔
      ∃ (v : Fin m → ↥d) (w : Fin k → ↥d), e = env v w := by
  constructor
  · rintro ⟨r,s,hr,hs,h⟩
    obtain ⟨v,hv⟩ := (W.tuple_iff hd r.property (addr_inj 0)).mp hr
    obtain ⟨w,hw⟩ := (W.tuple_iff hd s.property (addr_inj 1)).mp hs
    refine ⟨v,w,?_⟩
    rw [split_env,← hv,← hw]
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_union]
    constructor
    · intro hz
      exact (h ⟨_,W.tr.mem_trans hz he⟩).mp hz
    · intro hz
      have t := W.tr.mem_trans (ZFSet.mem_union.mpr hz) (W.join r.property s.property)
      exact (h ⟨_,t⟩).mpr hz
  · rintro ⟨v,w,rfl⟩
    have hr := W.tuple_mem hd (addr 0) (fun _ => W.pair (W.num _) (W.num _)) v
    have hs := W.tuple_mem hd (addr 1) (fun _ => W.pair (W.num _) (W.num _)) w
    exact ⟨⟨_,hr⟩,⟨_,hs⟩,(W.tuple_iff hd hr (addr_inj 0)).mpr ⟨_,rfl⟩,
      (W.tuple_iff hd hs (addr_inj 1)).mpr ⟨_,rfl⟩,
      fun z => by rw [split_env,ZFSet.mem_union]⟩

/-- The raw rule relation intentionally allows extraneous rows. The full
interpreter validates both arities, the syntax and the exact environment. -/
def holds (d m k c e : ZFSet.{u}) : Prop :=
  m ∈ (ω : Ordinal).toZFSet ∧ k ∈ (ω : Ordinal).toZFSet ∧ W.accepted m k c ∧
    W.isEnv d m k e ∧ ValidAt W.X d W.A (key m k c e) tags

theorem holds_iff (hd : d ∈ W.X) (he : e ∈ W.X) {c : ZFSet.{u}} :
    W.holds d (numeral m) (numeral k) c e ↔
      ∃ (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥d) (w : Fin k → ↥d),
        syntaxCode φ = c ∧ e = env v w ∧
          @BoundedFormula.Realize language _ (structureOn W.A d) _ _ φ v w := by
  constructor
  · rintro ⟨_,_,a,b,t⟩
    obtain ⟨φ,rfl,_⟩ := W.accepted_iff.mp a
    obtain ⟨v,w,rfl⟩ := (W.env_iff hd he).mp b
    exact ⟨φ,v,w,rfl,rfl,(W.true_iff hd φ v w).mp t⟩
  · rintro ⟨φ,v,w,rfl,rfl,t⟩
    exact ⟨numeral_mem_omega _,numeral_mem_omega _,W.parse_complete φ,
      (W.env_iff hd he).mpr ⟨v,w,rfl⟩,(W.true_iff hd φ v w).mpr t⟩

theorem holds_row (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k)
    (v : Fin m → ↥d) (w : Fin k → ↥d) :
    W.holds d (numeral m) (numeral k) (syntaxCode φ) (env v w) ↔
      @BoundedFormula.Realize language _ (structureOn W.A d) _ _ φ v w :=
  ⟨fun h => (W.true_iff hd φ v w).mp h.2.2.2.2, fun h =>
    (W.holds_iff hd (W.env_mem hd v w)).mpr ⟨φ,v,w,rfl,rfl,h⟩⟩

end World

namespace DP
variable {d n m k c e : Fn.{u} I}

theorem tuple (b : ZFSet.{u} → ZFSet.{u})
    (hb : ∀ {J : Type} {x : Fn.{u} J}, DF x → DF (I := J) (fun W v => b (x W v)))
    (hd : DF d) (hn : DF n) (he : DF e) :
    DP (I := I) (fun W v => W.isTuple b (d W v) (n W v) (e W v)) := by
  have i := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have x := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have test := (((hb i.up.up).pair y).mem he.up.up.up).iff (x.up.eq y)
  have total := ((i.mem hn.up).imp (((x.mem hd.up.up).and test.all).ex)).all
  have shape := (x.up.mem hn.up.up.up).and ((y.mem hd.up.up.up).and
    (i.up.up.eq ((hb x.up).pair y)))
  exact total.and (((i.mem he.up).imp shape.ex.ex).all)

theorem env (hd : DF d) (hm : DF m) (hk : DF k) (he : DF e) :
    DP (I := I) (fun W v => W.isEnv (d W v) (m W v) (k W v) (e W v)) := by
  have r := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have s := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have z := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have t := tuple (addr 0) (fun x => (DF.num 0).pair x) hd.up.up hm.up.up r
  have u := tuple (addr 1) (fun x => (DF.num 1).pair x) hd.up.up hk.up.up s
  exact (t.and (u.and (((z.mem he.up.up.up).iff ((z.mem r.up).or (z.mem s.up))).all))).ex.ex

theorem holds (hd : DF d) (hm : DF m) (hk : DF k) (hc : DF c) (he : DF e) :
    DP (I := I) (fun W v => W.holds (d W v) (m W v) (k W v) (c W v) (e W v)) :=
  (hm.mem DF.omega).and ((hk.mem DF.omega).and ((accepted hm hk hc).and
    ((env hd hm hk he).and (valid hd (hm.key hk hc he)))))

end DP

/-- Arguments are d, free width, bound width, syntax, environment. -/
def checkedSat : language.Formula (Fin 5) :=
  (DP.holds (DF.var.{u} (I := Fin 5) 0) (DF.var 1) (DF.var 2) (DF.var 3) (DF.var 4)).choose

theorem checkedSat_iff (W : World.{u}) (D a b c e : W.X) :
    checkedSat.{u}.Realize ![D,a,b,c,e] ↔
      ∃ (m k : ℕ) (φ : language.BoundedFormula (Fin m) k)
        (v : Fin m → ↥D.val) (w : Fin k → ↥D.val),
        a.val = numeral m ∧ b.val = numeral k ∧ syntaxCode φ = c.val ∧ e.val = env v w ∧
          @BoundedFormula.Realize language _ (structureOn W.A D.val) _ _ φ v w := by
  have t : checkedSat.{u}.Realize ![D,a,b,c,e] ↔ W.holds D.val a.val b.val c.val e.val :=
    (DP.holds (DF.var.{u} (I := Fin 5) 0) (DF.var 1) (DF.var 2) (DF.var 3) (DF.var 4)).choose_spec
      W ![D,a,b,c,e]
  rw [t]
  constructor
  · intro h
    obtain ⟨m,hm⟩ := mem_ω.mp h.1
    obtain ⟨k,hk⟩ := mem_ω.mp h.2.1
    rw [hm,hk] at h
    obtain ⟨φ,v,w,g⟩ := (W.holds_iff D.property e.property).mp h
    exact ⟨m,k,φ,v,w,hm,hk,g⟩
  · rintro ⟨m,k,φ,v,w,ha,hb,h⟩
    rw [ha,hb]
    exact (W.holds_iff D.property e.property).mpr ⟨φ,v,w,h⟩

namespace World
variable (W : World.{u})

/-- The head variable is supplied separately. In particular, when d is
empty this still checks the arity, code and parameter tuple. -/
def defines (y d : ZFSet.{u}) : Prop :=
  ∃ n c p : W.X, n.val ∈ (ω : Ordinal).toZFSet ∧
    W.accepted (insert n.val n.val) (numeral 0) c.val ∧
    W.isTuple tailAddr d n.val p.val ∧
    ∀ x : W.X, x.val ∈ y ↔ x.val ∈ d ∧
      W.holds d (insert n.val n.val) (numeral 0) c.val
        (insert (ZFSet.pair (freeKey 0) x.val) p.val)

theorem defines_iff (y d : W.X) :
    W.defines y.val d.val ↔ DefinableOver W.A d.val y.val := by
  have test {n : ℕ} (φ : language.Formula (Fin (n+1))) (q : Fin n → ↥d.val) (x : d.val) :
      W.holds d.val (insert (numeral n) (numeral n)) (numeral 0) (syntaxCode φ)
          (insert (ZFSet.pair (freeKey 0) x.val) (tuple tailAddr q)) ↔
        @Formula.Realize language _ (structureOn W.A d.val) _ φ (Fin.cons x q) := by
    rw [← cons_env,← next_num]
    exact W.holds_row d.property φ (Fin.cons x q) Fin.elim0
  constructor
  · rintro ⟨n,c,p,hn,hc,hp,h⟩
    obtain ⟨a,ha⟩ := mem_ω.mp hn
    rw [ha,← next_num] at hc
    rw [ha] at hp h
    obtain ⟨φ,hφ,_⟩ := W.accepted_iff.mp hc
    obtain ⟨q,hq⟩ := (W.tuple_iff d.property p.property tail_inj).mp hp
    rw [← hφ,hq] at h
    refine ⟨fun z hz => ((h ⟨_,W.tr.mem_trans hz y.property⟩).mp hz).1,a,φ,q,?_⟩
    intro x
    exact (h ⟨_,W.tr.mem_trans x.property d.property⟩).trans
      ((and_iff_right x.property).trans (test φ q x))
  · rintro ⟨sub,n,φ,q,h⟩
    have hp := W.tuple_mem d.property tailAddr (fun i =>
      W.pair (W.num 0) (W.ins (W.num i) (W.num i))) q
    refine ⟨⟨_,W.num n⟩,⟨_,W.code_mem φ⟩,⟨_,hp⟩,numeral_mem_omega n,?_,
      (W.tuple_iff d.property hp tail_inj).mpr ⟨q,rfl⟩,?_⟩
    · have e := W.parse_complete φ
      rw [next_num] at e
      exact e
    · intro x
      constructor
      · intro hx
        have xd := sub hx
        exact ⟨xd,(test φ q ⟨_,xd⟩).mpr ((h ⟨_,xd⟩).mp hx)⟩
      · rintro ⟨xd,t⟩
        exact (h ⟨_,xd⟩).mpr ((test φ q ⟨_,xd⟩).mp t)

end World

theorem DP.defines (hy : DF f) (hd : DF g) :
    DP (I := I) (fun W v => W.defines (f W v) (g W v)) := by
  have n := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up
  have c := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have p := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have x := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have d := hd.up.up.up
  have a := DP.accepted (n.ins n) (DF.num 0) c
  have b := DP.tuple tailAddr (fun i => (DF.num 0).pair (i.ins i)) d n p
  have e := (((DF.num 0).pair (DF.num 0)).pair x).ins p.up
  have t := DP.holds d.up (n.ins n).up (DF.num 0) c.up e
  have h := ((x.mem hy.up.up.up.up).iff ((x.mem d.up).and t)).all
  exact ((n.mem DF.omega).and (a.and (b.and h))).ex.ex.ex

end IU.CardinalFoundation.Relative.Internal

namespace IU.CardinalFoundation.Relative
open FirstOrder FirstOrder.Language Mark IndiscernibleTerms Internal
universe u

/-- One formula, with arguments y and D. No ordinal or syntax catalog
is a free parameter. The universe only fixes the semantic theorem. -/
def defMember : language.Formula (Fin 2) :=
  (DP.defines (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {κ : Cardinal.{u}}
  {A : ZFSet.{u}} {γ : Ordinal.{u}} (H : LevelObservation level) (hκ : κ.IsInaccessible)
  (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord) (hA : A ⊆ γ.toZFSet) (hγ : γ < κ.ord)

include H hκ good hA hγ

theorem LevelObservation.realize_defMember (y D : level A κ.ord) :
    @Formula.Realize language _ (structureOn A (level A κ.ord)) _ defMember.{u} ![y,D] ↔
      DefinableOver A D.val y.val := by
  let W : World.{u} := ⟨level,A,κ,γ,H,hκ,good,hA,hγ⟩
  exact ((DP.defines (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose_spec W ![y,D]).trans
    (W.defines_iff y D)

/-- Every individual definable subset of a member of X is already in X.
No set of all subsets is used. -/
theorem LevelObservation.definableOver_mem (D : level A κ.ord) {z : ZFSet.{u}}
    (hz : DefinableOver A D.val z) : z ∈ level A κ.ord := by
  let X := level A κ.ord
  let := structureOn A X
  obtain ⟨sub,n,φ,p,h⟩ := hz
  have tr := H.transitive A κ.ord
  let lift : ↥D.val → ↥X := fun x => ⟨_, tr.mem_trans x.property D.property⟩
  let σ : Fin (n+1) → Fin (n+2) := Fin.cons 0 (fun i => i.succ.succ)
  let q : Fin (n+1) → ↥X := Fin.cons D (lift ∘ p)
  let ψ : language.Formula (Fin (n+2)) := within σ 1 φ
  obtain ⟨s,hs⟩ := H.separation hκ good hA hγ D q ψ
  have test (x : D.val) : ψ.Realize (Fin.cons (lift x) q) ↔ x.val ∈ z := by
    refine Iff.trans ?_ (h x).symm
    apply realize_within A X tr D σ 1 (Fin.cons (lift x) q) (Fin.cons x p) rfl _
      φ default default (fun i => Fin.elim0 i)
    intro i
    cases i using Fin.cases <;> rfl
  suffices s.val = z from this ▸ s.property
  apply ZFSet.ext
  intro y
  constructor
  · intro hy
    obtain ⟨hd,t⟩ := (hs ⟨_,tr.mem_trans hy s.property⟩).mp hy
    exact (test ⟨_,hd⟩).mp t
  · intro hy
    have hd := sub hy
    exact (hs (lift ⟨_,hd⟩)).mpr ⟨hd,(test ⟨_,hd⟩).mpr hy⟩

theorem LevelObservation.defMember_succ (y : level A κ.ord) {α : Ordinal.{u}}
    (hα : α + 1 < κ.ord) :
    @Formula.Realize language _ (structureOn A (level A κ.ord)) _ defMember.{u}
      ![y,⟨_,H.monotone A hα.le (H.mem_succ A α)⟩] ↔ y.val ∈ level A (α + 1) :=
  (H.realize_defMember hκ good hA hγ y _).trans (H.succ A α y.val).symm

end IU.CardinalFoundation.Relative
