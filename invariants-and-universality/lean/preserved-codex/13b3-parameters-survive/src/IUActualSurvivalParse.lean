import IUActualSurvivalReplace
import IUActualRelativeDefFamily

/-! The public finite certificates of IUActualRelativeInternalDef
generalized to a transitive generic extension with arbitrary ordinal height.
No inaccessible cardinal or global Good hypothesis is needed here. -/

noncomputable section
namespace IU.CardinalFoundation.Survival.Inner
open FirstOrder FirstOrder.Language Relative Mark IndiscernibleTerms Inside IUActualGroundForcing
open Relative.Internal (next_num mem_nat mem_ω)
open scoped Ordinal
universe u

structure World where
  arena : Arena.{u}
  schemes : Schemes arena
  level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}
  H : LevelObservation level
  θ : Ordinal.{u}
  lim : Order.IsSuccLimit θ
  infinite : ω < θ
  ord : ∀ a : Ordinal.{u}, a.toZFSet ∈ arena.X ↔ a < θ
  cover : ∀ ⦃x y⦄, x ∈ arena.X → y ∈ arena.X →
    ∃ E ∈ arena.X, E.IsTransitive ∧ x ∈ E ∧ y ∈ E ∧ Elementary arena.A E arena.A arena.X

namespace World
variable (W : World.{u}) {x y : ZFSet.{u}} {m : ℕ}

def X := W.arena.X
def A := W.arena.A

theorem tr : W.X.IsTransitive := W.arena.tr
theorem omega_mem : (ω : Ordinal.{u}).toZFSet ∈ W.X := (W.ord _).mpr W.infinite
theorem num (n : ℕ) : numeral n ∈ W.X := W.tr.mem_trans (numeral_mem_omega n) W.omega_mem
theorem empty : (∅ : ZFSet) ∈ W.X := by simpa [numeral] using W.num 0
theorem singleton (hx : x ∈ W.X) : ({x} : ZFSet) ∈ W.X := W.arena.base.singleton hx
theorem pair (hx : x ∈ W.X) (hy : y ∈ W.X) : ZFSet.pair x y ∈ W.X := W.arena.base.pair hx hy
theorem big (hx : x ∈ W.X) : ZFSet.sUnion x ∈ W.X := W.arena.base.sUnion hx
theorem join (hx : x ∈ W.X) (hy : y ∈ W.X) : x ∪ y ∈ W.X := W.arena.base.union hx hy

theorem ins (hx : x ∈ W.X) (hy : y ∈ W.X) : insert x y ∈ W.X := by
  convert W.join (W.singleton hx) hy using 1
  ext z
  rw [ZFSet.mem_insert_iff,ZFSet.mem_union,ZFSet.mem_singleton]

theorem coords (h : ZFSet.pair x y ∈ W.X) : x ∈ W.X ∧ y ∈ W.X := by
  have hxy : ({x,y} : ZFSet) ∈ W.X := W.tr.mem_trans (ZFSet.mem_pair.mpr (.inr rfl)) h
  exact ⟨W.tr.mem_trans (ZFSet.mem_pair.mpr (.inl rfl)) hxy,
    W.tr.mem_trans (ZFSet.mem_pair.mpr (.inr rfl)) hxy⟩

theorem separation (d : W.X) (p : Fin m → ↥W.X) (φ : language.Formula (Fin (m+1))) :
    letI := structureOn W.A W.X
    ∃ s : W.X, ∀ y : W.X, y.val ∈ s.val ↔ y.val ∈ d.val ∧ φ.Realize (Fin.cons y p) := by
  let R (U : Arena.{u}) (v : Survival.Val (Fin m) U) (y : ZFSet.{u}) :=
    ∃ hy : y ∈ U.X, @Formula.Realize language _ (structureOn U.A U.X) _ φ
      (Fin.cons ⟨y,hy⟩ v)
  have dp : Survival.DP (I := Fin m ⊕ Fin 1)
      (fun U v => R U (v ∘ Sum.inl) (v (.inr 0)).val) := by
    refine ⟨φ.relabel (Fin.cons (.inr 0) Sum.inl), fun U v => ?_⟩
    let := structureOn U.A U.X
    rw [Formula.realize_relabel]
    have e : v ∘ (Fin.cons (α := fun _ => Fin m ⊕ Fin 1) (.inr 0) Sum.inl) =
        Fin.cons (v (.inr 0)) (v ∘ Sum.inl) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [e]
    exact ⟨fun h => ⟨(v (.inr 0)).prop,h⟩,fun ⟨_,h⟩ => h⟩
  obtain ⟨s,hs,t⟩ := W.schemes.separate R dp p d.prop
  exact ⟨⟨s,hs⟩,fun y => (t _ y.prop).trans
    (and_congr_right fun _ => ⟨fun ⟨_,h⟩ => h,fun h => ⟨y.prop,h⟩⟩)⟩

theorem functional_replacement (d : W.X) (p : Fin m → ↥W.X)
    (φ : language.Formula (Fin (m+2))) :
    letI := structureOn W.A W.X
    (∀ x : W.X, x.val ∈ d.val → ∃! y : W.X, φ.Realize (Fin.cons y (Fin.cons x p))) →
    ∃ s : W.X, ∀ y : W.X, y.val ∈ s.val ↔
      ∃ x : W.X, x.val ∈ d.val ∧ φ.Realize (Fin.cons y (Fin.cons x p)) := by
  let := structureOn W.A W.X
  intro total
  let R (U : Arena.{u}) (v : Survival.Val (Fin m) U) (x y : ZFSet.{u}) :=
    ∃ hx : x ∈ U.X, ∃ hy : y ∈ U.X, @Formula.Realize language _ (structureOn U.A U.X) _ φ
      (Fin.cons ⟨y,hy⟩ (Fin.cons ⟨x,hx⟩ v))
  have dp : Survival.DP (I := Fin m ⊕ Fin 2)
      (fun U v => R U (v ∘ Sum.inl) (v (.inr 0)).val (v (.inr 1)).val) := by
    let ρ : Fin (m+2) → Fin m ⊕ Fin 2 := Fin.cons (.inr 1) (Fin.cons (.inr 0) Sum.inl)
    refine ⟨φ.relabel ρ, fun U v => ?_⟩
    let := structureOn U.A U.X
    rw [Formula.realize_relabel]
    have e : v ∘ ρ = Fin.cons (v (.inr 1)) (Fin.cons (v (.inr 0)) (v ∘ Sum.inl)) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> simp [ρ]
    rw [e]
    exact ⟨fun h => ⟨(v (.inr 0)).prop,(v (.inr 1)).prop,h⟩,fun ⟨_,_,h⟩ => h⟩
  obtain ⟨s,hs,t⟩ := W.schemes.replace R dp p _ d.prop (by
    intro x hx
    obtain ⟨y,h,u⟩ := total ⟨_,W.tr.mem_trans hx d.prop⟩ hx
    refine ⟨_,y.prop,⟨W.tr.mem_trans hx d.prop,y.prop,h⟩,?_⟩
    rintro z hz ⟨_,_,h'⟩
    exact congrArg Subtype.val (u ⟨z,hz⟩ h'))
  refine ⟨⟨s,hs⟩,fun y => (t _ y.prop).trans ?_⟩
  exact ⟨fun ⟨x,hx,h,_,f⟩ => ⟨⟨x,h⟩,hx,f⟩,fun ⟨x,hx,f⟩ => ⟨x.val,hx,x.prop,y.prop,f⟩⟩

end World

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

end DP

/-- Instantiate every field on the actual extension of the relative class.
The bounds are witnessed by the very same restrictions of P. -/
def genericWorld {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}
    (H : LevelObservation level) (B : ZFSet.{u}) {θ : Ordinal.{u}}
    (hθ : Order.IsSuccLimit θ) (inf : ω < θ)
    (cuts : ∀ a < θ, ∃ c < θ, a < c ∧ Elementary B (level B c) B (level B θ))
    (P : InternalForcing (level B θ)) {G : Set P.Conditions}
    (hg : Generic P G) {R : ZFSet.{u}} (hR : R ∈ level B θ) : World.{u} where
  arena := extensionArena (W := groundArena H B hθ) P (groundSchemes H B hθ cuts) hg R
  schemes := extensionSchemes H B hθ cuts P hg hR
  level := level
  H := H
  θ := θ
  lim := hθ
  infinite := inf
  ord := ordinal_extension_level H P (groundSchemes H B hθ cuts).check hg
  cover := by
    intro x y hx hy
    obtain ⟨Z,hz,t,h,k,e⟩ := bounded_extension_cut H B hθ cuts P hg hR ⟨x,hx⟩
      (fun _ : Fin 1 => ⟨y,hy⟩)
    exact ⟨Z,hz,t,h,k 0,e⟩

end IU.CardinalFoundation.Survival.Inner
