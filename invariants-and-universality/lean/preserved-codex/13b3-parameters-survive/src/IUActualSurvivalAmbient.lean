import IUActualSurvivalClass
import IUActualRelativeCutTemplate

/-!
# Uniform local satisfaction and bounded levels in the ambient set universe

All quantifiers below use the transitive membership carrier itself. There
are two ways to obtain the witnesses. A cover by smaller worlds supplies
actual tables and bounded histories, without any assumption of elementarity
of the cover. Alternatively Separation, Replacement and the internal
power set suffice. The verification of a candidate is common to both cases.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival.Ambient
open FirstOrder FirstOrder.Language Relative Mark IndiscernibleTerms Inside IUActualGroundForcing
open Relative.Internal (next_num mem_nat mem_ω)
open scoped Ordinal
universe u

def Covered (X : ZFSet.{u}) (θ : Ordinal.{u}) : Prop :=
  ∀ ⦃x y⦄, x ∈ X → y ∈ X →
    ∃ V : Inner.World.{u}, V.X ⊆ X ∧ x ∈ V.X ∧ y ∈ V.X ∧
      V.θ = θ ∧ V.level = CutTemplate.levels

def Normal (X : ZFSet.{u}) (tr : X.IsTransitive) : Prop :=
  ∃ b : GroundBase X, Schemes ⟨X,∅,tr,b⟩ ∧
    ∀ d ∈ X, ∃ s ∈ X, ∀ z ∈ X, z ∈ s ↔ z ⊆ d

structure World where
  X : ZFSet.{u}
  θ : Ordinal.{u}
  tr : X.IsTransitive
  ord : ∀ a : Ordinal.{u}, a.toZFSet ∈ X ↔ a < θ
  omega_mem : (ω : Ordinal.{u}).toZFSet ∈ X
  cover : Covered X θ ∨ Normal X tr

namespace World
variable (W : World.{u}) {x y : ZFSet.{u}} {m : ℕ}

def A (_ : World.{u}) : ZFSet.{u} := ∅
def level (_ : World.{u}) := CutTemplate.levels.{u}
theorem H : LevelObservation W.level := CutTemplate.observed
theorem infinite : ω < W.θ := (W.ord _).mp W.omega_mem

theorem num (n : ℕ) : numeral n ∈ W.X := W.tr.mem_trans (numeral_mem_omega n) W.omega_mem
theorem empty : (∅ : ZFSet) ∈ W.X := by simpa [numeral] using W.num 0

theorem singleton (hx : x ∈ W.X) : ({x} : ZFSet) ∈ W.X := by
  rcases W.cover with c | ⟨b,_,_⟩
  · obtain ⟨V,s,h,_,_,_⟩ := c hx hx
    exact s (V.singleton h)
  · exact b.singleton hx

theorem pair (hx : x ∈ W.X) (hy : y ∈ W.X) : ZFSet.pair x y ∈ W.X := by
  rcases W.cover with c | ⟨b,_,_⟩
  · obtain ⟨V,s,h,k,_,_⟩ := c hx hy
    exact s (V.pair h k)
  · exact b.pair hx hy

theorem big (hx : x ∈ W.X) : ZFSet.sUnion x ∈ W.X := by
  rcases W.cover with c | ⟨b,_,_⟩
  · obtain ⟨V,s,h,_,_,_⟩ := c hx hx
    exact s (V.big h)
  · exact b.sUnion hx

theorem join (hx : x ∈ W.X) (hy : y ∈ W.X) : x ∪ y ∈ W.X := by
  rcases W.cover with c | ⟨b,_,_⟩
  · obtain ⟨V,s,h,k,_,_⟩ := c hx hy
    exact s (V.join h k)
  · exact b.union hx hy

theorem ins (hx : x ∈ W.X) (hy : y ∈ W.X) : insert x y ∈ W.X := by
  convert W.join (W.singleton hx) hy using 1
  ext z
  rw [ZFSet.mem_insert_iff,ZFSet.mem_union,ZFSet.mem_singleton]

theorem coords (h : ZFSet.pair x y ∈ W.X) : x ∈ W.X ∧ y ∈ W.X := by
  have hxy : ({x,y} : ZFSet) ∈ W.X := W.tr.mem_trans (ZFSet.mem_pair.mpr (.inr rfl)) h
  exact ⟨W.tr.mem_trans (ZFSet.mem_pair.mpr (.inl rfl)) hxy,
    W.tr.mem_trans (ZFSet.mem_pair.mpr (.inr rfl)) hxy⟩

theorem lim : Order.IsSuccLimit W.θ := by
  rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
  refine ⟨(lt_of_le_of_lt bot_le W.infinite).ne', fun i hi => ?_⟩
  have h := (W.ord i).mpr hi
  apply (W.ord _).mp
  rw [Order.succ_eq_add_one,Ordinal.toZFSet_add_one]
  exact W.ins h h

theorem separation (normal : Normal W.X W.tr) (d : W.X) (p : Fin m → ↥W.X) (φ : language.Formula (Fin (m+1))) :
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
  obtain ⟨_,schemes,_⟩ := normal
  obtain ⟨s,hs,t⟩ := schemes.separate R dp p d.prop
  exact ⟨⟨s,hs⟩,fun y => (t _ y.prop).trans
    (and_congr_right fun _ => ⟨fun ⟨_,h⟩ => h,fun h => ⟨y.prop,h⟩⟩)⟩

theorem functional_replacement (normal : Normal W.X W.tr) (d : W.X) (p : Fin m → ↥W.X)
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
  obtain ⟨_,schemes,_⟩ := normal
  obtain ⟨s,hs,t⟩ := schemes.replace R dp p _ d.prop (by
    intro x hx
    obtain ⟨y,h,u⟩ := total ⟨_,W.tr.mem_trans hx d.prop⟩ hx
    refine ⟨_,y.prop,⟨W.tr.mem_trans hx d.prop,y.prop,h⟩,?_⟩
    rintro z hz ⟨_,_,h'⟩
    exact congrArg Subtype.val (u ⟨z,hz⟩ h'))
  refine ⟨⟨s,hs⟩,fun y => (t _ y.prop).trans ?_⟩
  exact ⟨fun ⟨x,hx,h,_,f⟩ => ⟨⟨x,h⟩,hx,f⟩,fun ⟨x,hx,f⟩ => ⟨x.val,hx,x.prop,y.prop,f⟩⟩

end World

section Syntax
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

end Syntax

section Satisfaction
open FirstOrder FirstOrder.Language Relative Mark IndiscernibleTerms Inside
open Relative.Internal (next_num mem_nat mem_ω addr addr_inj indices tuple tailAddr tail_inj)
open Relative.Internal.World (env_free env_empty unsnoc needs Domain needs_mono domain_add
  domain_join covers split_env cons_env)
open scoped Ordinal
attribute [local instance] structureOnX
variable {I : Type} {f g a : Fn.{u} I}

namespace World
variable (W : World.{u}) {d e a : ZFSet.{u}} {n m k : ℕ}

/-- A literal range produced by the checked Replacement schema. -/
theorem image (normal : Normal W.X W.tr) (hd : d ∈ W.X) (F : ZFSet.{u} → ZFSet.{u})
    (hf : ∀ x ∈ W.X, F x ∈ W.X) {P : Pr.{u} (Fin (n+2))} (hp : DP P)
    (p : Fin n → ↥W.X)
    (spec : ∀ y x : W.X, P W (Fin.cons y (Fin.cons x p)) ↔ y.val = F x.val) :
    ZFSet.range (fun x : d => F x.val) ∈ W.X := by
  obtain ⟨φ,hφ⟩ := hp
  have test (y x : W.X) : φ.Realize (Fin.cons y (Fin.cons x p)) ↔ y.val = F x.val :=
    (hφ W _).trans (spec y x)
  have ht (x : W.X) (_ : x.val ∈ d) : ∃! y : W.X, φ.Realize (Fin.cons y (Fin.cons x p)) :=
    ⟨⟨_,hf _ x.property⟩,(test _ _).mpr rfl,fun y h => Subtype.ext ((test _ _).mp h)⟩
  obtain ⟨s,hs⟩ := W.functional_replacement normal ⟨d,hd⟩ p φ ht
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
theorem cross (normal : Normal W.X W.tr) (hd : d ∈ W.X) (he : e ∈ W.X) (ha : a ∈ W.X)
    (F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (defF : ∀ {J : Type} {x y t : Fn.{u} J}, DF x → DF y → DF t →
      DF (I := J) (fun U v => F (x U v) (y U v) (t U v))) :
    ∃ b ∈ W.X, ∀ z, z ∈ b ↔ ∃ x ∈ d, ∃ y ∈ e, z = F x y a := by
  let g (x : ZFSet.{u}) := ZFSet.range (fun y : e => F x y.val a)
  have vg (x : ZFSet.{u}) (hx : x ∈ W.X) : g x ∈ W.X := by
    have q (i : Fin 4) := DF.var.{u} i
    have fg := defF (q 2) (q 1) (q 3)
    refine W.image normal he (fun y => F x y a) ?_ ((q 0).eq fg) (n := 2)
      ![⟨x,hx⟩,⟨a,ha⟩] (fun _ _ => Iff.rfl)
    intro y hy
    exact fg.1 W ![⟨x,hx⟩,⟨y,hy⟩,⟨x,hx⟩,⟨a,ha⟩]
  have q (i : Fin 4) := DF.var.{u} i
  have z := DF.var.{u} (I := Fin 4 ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := (Fin 4 ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have t := (z.mem (q 0).up).iff (((y.mem (q 2).up.up).and
    (z.up.eq (defF (q 1).up.up y (q 3).up.up))).ex)
  have gg := W.image normal hd g vg t.all (n := 2) ![⟨e,he⟩,⟨a,ha⟩] (by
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

theorem extend (normal : Normal W.X W.tr) (he : e ∈ W.X) (hd : d ∈ W.X) (ha : a ∈ W.X) :
    ∃ b ∈ W.X, ∀ z, z ∈ b ↔ ∃ x ∈ e, ∃ y ∈ d, z = insert (ZFSet.pair a y) x :=
  W.cross normal he hd ha (fun x y t => insert (ZFSet.pair t y) x)
    (fun hx hy ht => (ht.pair hy).ins hx)

/-- The exact environment graphs, including the unique empty graph.
No default point of d is used in either successor step. -/
theorem valuations (hd : d ∈ W.X) (m k : ℕ) :
    ∃ b ∈ W.X, ∀ z, z ∈ b ↔ ∃ (v : Fin m → ↥d) (w : Fin k → ↥d), z = env v w := by
  rcases W.cover with c | normal
  · obtain ⟨V,s,h,_,_,_⟩ := c hd hd
    obtain ⟨z,hz,e⟩ := V.valuations h m k
    exact ⟨z,s hz,e⟩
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
      obtain ⟨c,hc,s⟩ := W.extend normal hb hd (show freeKey m ∈ W.X from W.pair (W.num 0) (W.num m))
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
    obtain ⟨c,hc,s⟩ := W.extend normal hb hd (show boundKey k ∈ W.X from W.pair (W.num 1) (W.num k))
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

theorem block (normal : Normal W.X W.tr) (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k) :
    ∃ b ∈ W.X, ∀ z, z ∈ b ↔ ∃ (v : Fin m → ↥d) (w : Fin k → ↥d), z = row φ v w := by
  obtain ⟨b,hb,s⟩ := W.valuations hd m k
  have q (i : Fin 3) := DF.var.{u} i
  have t := (q 0).eq ((DF.num m).key (DF.num k) (q 2) (q 1))
  have h := W.image normal hb (fun e => key (numeral m) (numeral k) (syntaxCode φ) e)
    (fun _ he => W.pair (W.pair (W.num _) (W.num _)) (W.pair (W.code_mem φ) he))
    t (n := 1) (fun _ => ⟨_,W.code_mem φ⟩) (fun _ _ => Iff.rfl)
  refine ⟨_,h,fun z => ZFSet.mem_range.trans ?_⟩
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨v,w,he⟩ := (s _).mp a.property
    exact ⟨v,w,by rw [he]; rfl⟩
  · rintro ⟨v,w,rfl⟩
    exact ⟨⟨_,(s _).mpr ⟨v,w,rfl⟩⟩,rfl⟩

end World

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

end DP

theorem DP.validFor {D z A : Fn.{u} I} (hd : DF D) (ha : DF A) (hz : DF z) :
    DP (I := I) (fun W v => ValidAt W.X (D W v) (A W v) (z W v) tags) := by
  have r := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have t := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((DP.rules hd.up.up ha.up.up r t).and
    ((hz.up.up.mem r).and (hz.up.up.mem t))).ex.ex

namespace World
variable (W : World.{u}) (P : W.X) {d e R S z : ZFSet.{u}} {m k : ℕ}

/-- An external specification of the restriction. Its membership in X
will be proved via the internal rule test, never by taking a power set. -/
def partFor (d R : ZFSet.{u}) := ZFSet.sep (fun z => z ∈ TrueRows P.val d) R

theorem mem_partFor : z ∈ W.partFor P d R ↔ z ∈ R ∧ z ∈ TrueRows P.val d := ZFSet.mem_sep

theorem restrictedRulesFor (hd : d ∈ W.X) (h : Domain d R) :
    Rules W.X d P.val R (W.partFor P d R) tags := by
  intro m k b x y e hz
  have can := canonical_rules W.tr hd P.val m k b x y e (h.genuine hz)
  have down := h.down _ hz
  have root := (W.mem_partFor P (d := d) (R := R) (z :=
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
    rw [W.mem_partFor P,W.mem_partFor P,and_iff_right sub.1,and_iff_right sub.2]
    exact t
  · have sub := down.2 m.val k.val x.val y.val e.val (by rw [hb]; rfl)
    refine .inr (.inr (.inr (.inr (.inr ⟨hb,fun w hw => sub _ hw, t.trans ?_⟩))))
    exact forall_congr' fun w => forall_congr' fun hw =>
      ((W.mem_partFor P).trans (and_iff_right (sub w.val hw))).symm

theorem soundFor (hd : d ∈ W.X) (hz : z ∈ Rows d) (h : ValidAt W.X d P.val z tags) :
    z ∈ TrueRows P.val d := by
  obtain ⟨R,T,hr,hz',ht⟩ := h
  obtain ⟨_,m,k,φ,v,w,rfl⟩ := ZFSet.mem_sep.mp hz
  exact (row_true φ v w P.val).mpr ((rules_agree W.tr hd R.property hr φ v w hz').mp ht)

/-- For a new true row whose children are already covered, one insertion
in each of the two old tables certifies its truth. -/
theorem extendTrueFor (hd : d ∈ W.X) (hr : R ∈ W.X) (ht : W.partFor P d R ∈ W.X)
    (h : Domain d R) (hm : z ∈ W.X) (hz : z ∈ Rows d) (hn : needs d R z)
    (trueZ : z ∈ TrueRows P.val d) : ValidAt W.X d P.val z tags := by
  have eq : W.partFor P d (insert z R) = insert z (W.partFor P d R) := by
    apply ZFSet.ext
    intro x
    rw [W.mem_partFor P,ZFSet.mem_insert_iff,ZFSet.mem_insert_iff,W.mem_partFor P]
    constructor
    · rintro ⟨h1|h1,h2⟩
      · exact .inl h1
      · exact .inr ⟨h1,h2⟩
    · rintro (rfl|⟨h1,h2⟩)
      · exact ⟨.inl rfl,trueZ⟩
      · exact ⟨.inr h1,h2⟩
  have hp : W.partFor P d (insert z R) ∈ W.X := eq.symm ▸ W.ins hm ht
  have e : z ∈ insert z R := ZFSet.mem_insert_iff.mpr (.inl rfl)
  exact ⟨⟨_,W.ins hm hr⟩,⟨_,hp⟩,W.restrictedRulesFor P hd (domain_add h hz hn),
    e,(W.mem_partFor P).mpr ⟨e,trueZ⟩⟩

/-- A single Separation instance reads certificates inside X, including
both old and newly justified rows. -/
theorem addBlockFor (normal : Normal W.X W.tr) (hd : d ∈ W.X) (hr : R ∈ W.X) (ht : W.partFor P d R ∈ W.X)
    (h : Domain d R) (hs : S ∈ W.X) (gen : S ⊆ Rows d)
    (step : ∀ z ∈ S, needs d R z) : Domain d (R ∪ S) ∧ W.partFor P d (R ∪ S) ∈ W.X := by
  have dom : Domain d (R ∪ S) := by
    refine ⟨fun _ hz => (ZFSet.mem_union.mp hz).elim (fun r => h.genuine r) (fun s => gen s),?_⟩
    intro z hz
    apply needs_mono (R := R) _ (fun _ hx => ZFSet.mem_union.mpr (.inl hx))
    exact (ZFSet.mem_union.mp hz).elim (h.down z) (step z)
  refine ⟨dom,?_⟩
  have hu := W.join hr hs
  obtain ⟨φ,t⟩ := DP.validFor (DF.var.{u} (I := Fin 3) 1) (DF.var 2) (DF.var 0)
  obtain ⟨s,form⟩ := W.separation normal ⟨_,hu⟩
    (m := 2) ![⟨_,hd⟩,P] φ
  have spec (x : W.X) : x.val ∈ s.val ↔
      x.val ∈ R ∪ S ∧ ValidAt W.X d P.val x.val tags :=
    (form x).trans (and_congr_right fun _ => t W (Fin.cons x ![⟨_,hd⟩,P]))
  suffices s.val = W.partFor P d (R ∪ S) from this ▸ s.property
  apply ZFSet.ext
  intro z
  rw [W.mem_partFor P]
  constructor
  · intro hz
    obtain ⟨m,v⟩ := (spec ⟨_,W.tr.mem_trans hz s.property⟩).mp hz
    exact ⟨m,W.soundFor P hd (dom.genuine m) v⟩
  · rintro ⟨m,v⟩
    have hw := W.tr.mem_trans m hu
    apply (spec ⟨_,hw⟩).mpr
    refine ⟨m,?_⟩
    rcases ZFSet.mem_union.mp m with r|b
    · exact ⟨⟨_,hr⟩,⟨_,ht⟩,W.restrictedRulesFor P hd h,r,(W.mem_partFor P).mpr ⟨r,v⟩⟩
    · exact W.extendTrueFor P hd hr ht h hw (gen b) (step z b) v

theorem partFor_join (hd : W.partFor P d R ∈ W.X) (he : W.partFor P d S ∈ W.X) :
    W.partFor P d (R ∪ S) ∈ W.X := by
  have eq : W.partFor P d (R ∪ S) = W.partFor P d R ∪ W.partFor P d S := by
    apply ZFSet.ext
    intro a
    simp only [mem_partFor,ZFSet.mem_union,or_and_right]
  exact eq.symm ▸ W.join hd he

/-- The finite construction contains the entire block for each subformula.
All its rows, including repeated subexpressions, have canonical truth. -/
theorem tablesFor (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k) :
    ∃ R ∈ W.X, W.partFor P d R ∈ W.X ∧ Domain d R ∧ covers d R φ := by
  rcases W.cover with c | normal
  · obtain ⟨V,s,h,hp,_,_⟩ := c hd P.prop
    obtain ⟨T,ht,hu,e,r⟩ := V.tablesFor ⟨_,hp⟩ h φ
    exact ⟨T,s ht,s hu,e,r⟩
  have base : Domain d ∅ := by constructor <;> intros <;> simp_all
  have p0 : W.partFor P d ∅ ∈ W.X := by
    have h : W.partFor P d ∅ = ∅ := ZFSet.ext fun _ => by simp [mem_partFor]
    exact h.symm ▸ W.empty
  have appendBlock {j : ℕ} (ψ : language.BoundedFormula (Fin m) j)
      {Q : ZFSet.{u}} (hq : Q ∈ W.X) (tq : W.partFor P d Q ∈ W.X) (dq : Domain d Q)
      (deps : ∀ (v : Fin m → ↥d) (w : Fin j → ↥d), needs d Q (row ψ v w)) :
      ∃ R ∈ W.X, W.partFor P d R ∈ W.X ∧ Domain d R ∧ covers d R ψ := by
    obtain ⟨S,hs,s⟩ := W.block normal hd ψ
    have gen : S ⊆ Rows d := by
      intro z hz
      obtain ⟨v,w,rfl⟩ := (s z).mp hz
      exact row_valid ψ v w
    obtain ⟨e,p⟩ := W.addBlockFor P normal hd hq tq dq hs gen (by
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
    apply appendBlock _ (W.join hr hs) (W.partFor_join P tr ts) (domain_join dr ds)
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

/-- A single arena covers every valuation at the root and is closed under
all child requests. Its exact true part and the valuation roster are in X. -/
theorem predicateTables (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k) :
    ∃ V R T : W.X,
      (∀ z, z ∈ V.val ↔ ∃ (v : Fin m → ↥d) (w : Fin k → ↥d), z = env v w) ∧
      Domain d R.val ∧ covers d R.val φ ∧ Rules W.X d P.val R.val T.val tags ∧
      (∀ z, z ∈ T.val ↔ z ∈ R.val ∧ z ∈ TrueRows P.val d) ∧
      ∀ (v : Fin m → ↥d) (w : Fin k → ↥d), row φ v w ∈ T.val ↔
        @BoundedFormula.Realize language _ (structureOn P.val d) _ _ φ v w := by
  obtain ⟨V,hv,vals⟩ := W.valuations hd m k
  obtain ⟨R,hr,ht,h,c⟩ := W.tablesFor P hd φ
  have rules := W.restrictedRulesFor P hd h
  exact ⟨⟨_,hv⟩,⟨_,hr⟩,⟨_,ht⟩,vals,h,c,rules,fun _ => W.mem_partFor P,
    fun v w => rules_agree W.tr hd hr rules φ v w (c v w)⟩

theorem validFor_iff (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k)
    (v : Fin m → ↥d) (w : Fin k → ↥d) :
    ValidAt W.X d P.val (row φ v w) tags ↔
      @BoundedFormula.Realize language _ (structureOn P.val d) _ _ φ v w := by
  constructor
  · rintro ⟨R,T,h,r,t⟩
    exact (rules_agree W.tr hd R.property h φ v w r).mp t
  · intro t
    obtain ⟨_,R,T,_,_,r,h,_,q⟩ := W.predicateTables P hd φ
    exact ⟨R,T,h,r v w,(q v w).mpr t⟩

theorem predicate_truth_unique (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k)
    (v : Fin m → ↥d) (w : Fin k → ↥d) (R T R' T' : W.X)
    (h : Rules W.X d P.val R.val T.val tags) (h' : Rules W.X d P.val R'.val T'.val tags)
    (r : row φ v w ∈ R.val) (r' : row φ v w ∈ R'.val) :
    row φ v w ∈ T.val ↔ row φ v w ∈ T'.val :=
  (rules_agree W.tr hd R.property h φ v w r).trans
    (rules_agree W.tr hd R'.property h' φ v w r').symm

/-- The raw rule relation intentionally allows extraneous rows. The full
interpreter validates both arities, the syntax and the exact environment. -/
def holdsFor (A d m k c e : ZFSet.{u}) : Prop :=
  m ∈ (ω : Ordinal).toZFSet ∧ k ∈ (ω : Ordinal).toZFSet ∧ W.accepted m k c ∧
    W.isEnv d m k e ∧ ValidAt W.X d A (key m k c e) tags

theorem holdsFor_iff (hd : d ∈ W.X) (he : e ∈ W.X) {c : ZFSet.{u}} :
    W.holdsFor P.val d (numeral m) (numeral k) c e ↔
      ∃ (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥d) (w : Fin k → ↥d),
        syntaxCode φ = c ∧ e = env v w ∧
          @BoundedFormula.Realize language _ (structureOn P.val d) _ _ φ v w := by
  constructor
  · rintro ⟨_,_,a,b,t⟩
    obtain ⟨φ,rfl,_⟩ := W.accepted_iff.mp a
    obtain ⟨v,w,rfl⟩ := (W.env_iff hd he).mp b
    exact ⟨φ,v,w,rfl,rfl,(W.validFor_iff P hd φ v w).mp t⟩
  · rintro ⟨φ,v,w,rfl,rfl,t⟩
    exact ⟨numeral_mem_omega _,numeral_mem_omega _,W.parse_complete φ,
      (W.env_iff hd he).mpr ⟨v,w,rfl⟩,(W.validFor_iff P hd φ v w).mpr t⟩

theorem holdsFor_row (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k)
    (v : Fin m → ↥d) (w : Fin k → ↥d) :
    W.holdsFor P.val d (numeral m) (numeral k) (syntaxCode φ) (env v w) ↔
      @BoundedFormula.Realize language _ (structureOn P.val d) _ _ φ v w :=
  ⟨fun h => (W.validFor_iff P hd φ v w).mp h.2.2.2.2, fun h =>
    (W.holdsFor_iff P hd (W.env_mem hd v w)).mpr ⟨φ,v,w,rfl,rfl,h⟩⟩

end World

namespace DP
variable {d n m k c e : Fn.{u} I}

theorem holdsFor (hd : DF d) (hm : DF m) (hk : DF k) (hc : DF c) (he : DF e) (ha : DF a) :
    DP (I := I) (fun W v => W.holdsFor (a W v) (d W v) (m W v) (k W v) (c W v) (e W v)) :=
  (hm.mem DF.omega).and ((hk.mem DF.omega).and ((accepted hm hk hc).and
    ((env hd hm hk he).and (validFor hd ha (hm.key hk hc he)))))

end DP

/-- Arguments are d, free width, bound width, syntax, environment, predicate. -/
def relativeCheckedSat : language.Formula (Fin 6) :=
  (DP.holdsFor (DF.var.{u} (I := Fin 6) 0) (DF.var 1) (DF.var 2) (DF.var 3) (DF.var 4) (DF.var 5)).choose

theorem relativeCheckedSat_iff (W : World.{u}) (D a b c e P : W.X) :
    relativeCheckedSat.{u}.Realize ![D,a,b,c,e,P] ↔
      ∃ (m k : ℕ) (φ : language.BoundedFormula (Fin m) k)
        (v : Fin m → ↥D.val) (w : Fin k → ↥D.val),
        a.val = numeral m ∧ b.val = numeral k ∧ syntaxCode φ = c.val ∧ e.val = env v w ∧
          @BoundedFormula.Realize language _ (structureOn P.val D.val) _ _ φ v w := by
  have t : relativeCheckedSat.{u}.Realize ![D,a,b,c,e,P] ↔ W.holdsFor P.val D.val a.val b.val c.val e.val :=
    (DP.holdsFor (DF.var.{u} (I := Fin 6) 0) (DF.var 1) (DF.var 2) (DF.var 3) (DF.var 4) (DF.var 5)).choose_spec
      W ![D,a,b,c,e,P]
  rw [t]
  constructor
  · intro h
    obtain ⟨m,hm⟩ := mem_ω.mp h.1
    obtain ⟨k,hk⟩ := mem_ω.mp h.2.1
    rw [hm,hk] at h
    obtain ⟨φ,v,w,g⟩ := (W.holdsFor_iff P D.property e.property).mp h
    exact ⟨m,k,φ,v,w,hm,hk,g⟩
  · rintro ⟨m,k,φ,v,w,ha,hb,h⟩
    rw [ha,hb]
    exact (W.holdsFor_iff P D.property e.property).mpr ⟨φ,v,w,h⟩

/-- Read a genuine row at exactly its free and bound widths. -/
theorem relativeCheckedSat_row (W : World.{u}) (D P : W.X) {m k : ℕ}
    (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥D.val) (w : Fin k → ↥D.val) :
    relativeCheckedSat.{u}.Realize ![D,⟨_,W.num m⟩,⟨_,W.num k⟩,⟨_,W.code_mem φ⟩,
      ⟨_,W.env_mem D.property v w⟩,P] ↔
      @BoundedFormula.Realize language _ (structureOn P.val D.val) _ _ φ v w :=
  ((DP.holdsFor (DF.var.{u} (I := Fin 6) 0) (DF.var 1) (DF.var 2) (DF.var 3)
    (DF.var 4) (DF.var 5)).choose_spec W ![D,⟨_,W.num m⟩,⟨_,W.num k⟩,⟨_,W.code_mem φ⟩,
      ⟨_,W.env_mem D.property v w⟩,P]).trans (W.holdsFor_row P D.property φ v w)

namespace World
variable (W : World.{u})

/-- The head variable is supplied separately. In particular, when d is
empty this still checks the arity, code and parameter tuple. -/
def definesFor (A y d : ZFSet.{u}) : Prop :=
  ∃ n c p : W.X, n.val ∈ (ω : Ordinal).toZFSet ∧
    W.accepted (insert n.val n.val) (numeral 0) c.val ∧
    W.isTuple tailAddr d n.val p.val ∧
    ∀ x : W.X, x.val ∈ y ↔ x.val ∈ d ∧
      W.holdsFor A d (insert n.val n.val) (numeral 0) c.val
        (insert (ZFSet.pair (freeKey 0) x.val) p.val)

theorem definesFor_iff (P y d : W.X) :
    W.definesFor P.val y.val d.val ↔ DefinableOver P.val d.val y.val := by
  have test {n : ℕ} (φ : language.Formula (Fin (n+1))) (q : Fin n → ↥d.val) (x : d.val) :
      W.holdsFor P.val d.val (insert (numeral n) (numeral n)) (numeral 0) (syntaxCode φ)
          (insert (ZFSet.pair (freeKey 0) x.val) (tuple tailAddr q)) ↔
        @Formula.Realize language _ (structureOn P.val d.val) _ φ (Fin.cons x q) := by
    rw [← cons_env,← next_num]
    exact W.holdsFor_row P d.property φ (Fin.cons x q) Fin.elim0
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

theorem DP.definesFor (hy : DF f) (hd : DF g) (ha : DF a) :
    DP (I := I) (fun W v => W.definesFor (a W v) (f W v) (g W v)) := by
  have n := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up
  have c := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have p := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have x := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have d := hd.up.up.up
  have a := DP.accepted (n.ins n) (DF.num 0) c
  have b := DP.tuple tailAddr (fun i => (DF.num 0).pair (i.ins i)) d n p
  have e := (((DF.num 0).pair (DF.num 0)).pair x).ins p.up
  have t := DP.holdsFor d.up (n.ins n).up (DF.num 0) c.up e ha.up.up.up.up
  have h := ((x.mem hy.up.up.up.up).iff ((x.mem d.up).and t)).all
  exact ((n.mem DF.omega).and (a.and (b.and h))).ex.ex.ex

/-- One formula in the ambient relative language. At (y,D,P), P supplies
the unary predicate of the interpreted structure on the members of D. -/
def relativeDefMember : language.Formula (Fin 3) :=
  (DP.definesFor (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose

theorem World.realize_relativeDefMember (W : World.{u}) (y D P : W.X) :
    relativeDefMember.{u}.Realize ![y,D,P] ↔ DefinableOver P.val D.val y.val :=
  ((DP.definesFor (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose_spec
    W ![y,D,P]).trans (W.definesFor_iff P y D)

end Satisfaction

section Family
open FirstOrder FirstOrder.Language Mark
open Relative (language structureOn DefinableOver Elementary extensionFormula)
attribute [local instance] structureOnX

theorem realize_extensionFormula {n : ℕ} (W : World.{u}) (test : language.Formula (Fin (n+1)))
    (s : W.X) (p : Fin n → ↥W.X) :
    (extensionFormula test).Realize (Fin.cons s p) ↔
      ∀ z : W.X, z.val ∈ s.val ↔ test.Realize (Fin.cons z p) := by
  let arg : Fin (n+1) → Fin (n+1) ⊕ Fin 1 :=
    Fin.cons (.inr 0) (fun i => .inl i.succ)
  have e (v : Fin 1 → ↥W.X) :
      Sum.elim (Fin.cons s p) v ∘ arg = Fin.cons (v 0) p := by
    funext i
    cases i using Fin.cases <;> simp [arg]
  rw [extensionFormula,Formula.realize_iAlls]
  simp only [Formula.realize_iff,Formula.realize_rel₂,Formula.realize_relabel]
  constructor
  · intro h z
    have hz := h (fun _ => z)
    rw [e] at hz
    exact hz
  · intro h v
    rw [e]
    exact h (v 0)

/-- Free coordinates are the proposed family, its domain and the predicate. -/
def relativeDefFamilyFormula : language.Formula (Fin 3) :=
  extensionFormula (n := 2) relativeDefMember.{u}

namespace World
variable (W : World.{u})

theorem relativeDefFamilyBound (D P : W.X) :
    ∃ E ∈ W.X, ∀ z : ZFSet.{u}, DefinableOver P.val D.val z → z ∈ E := by
  rcases W.cover with c | normal
  · obtain ⟨V,s,d,p,_,_⟩ := c D.prop P.prop
    obtain ⟨E,h,e⟩ := V.relativeDefFamilyBound ⟨_,d⟩ ⟨_,p⟩
    exact ⟨E,s h,e⟩
  · have power := normal.choose_spec.2
    obtain ⟨E,he,t⟩ := power D.val D.prop
    refine ⟨E,he,fun z hz => ?_⟩
    obtain ⟨_,n,φ,p,test⟩ := DefinableOver.guard_in_transitive W.tr W.A D P hz
    obtain ⟨y,hy⟩ := W.separation normal D p φ
    have e : y.val = z := by
      apply ZFSet.ext
      intro x
      constructor
      · intro h
        let a : W.X := ⟨_,W.tr.mem_trans h y.prop⟩
        exact (test a).mpr ((hy a).mp h).2
      · intro h
        let a : W.X := ⟨_,W.tr.mem_trans (hz.1 h) D.prop⟩
        exact (hy a).mpr ⟨hz.1 h,(test a).mp h⟩
    exact (t z (e ▸ y.prop)).mpr hz.1


theorem relativeDefinableOver_mem (D P : W.X)
    {z : ZFSet.{u}} (hz : DefinableOver P.val D.val z) : z ∈ W.X := by
  obtain ⟨E,hE,bound⟩ := W.relativeDefFamilyBound D P
  exact W.tr.mem_trans (bound z hz) hE

/-- The family is a single internal set with an external membership iff. -/
theorem relativeDefFamily (D P : W.X) :
    ∃! s : W.X, ∀ z : ZFSet.{u}, z ∈ s.val ↔ DefinableOver P.val D.val z := by
  rcases W.cover with c | normal
  · obtain ⟨V,s,d,p,_,_⟩ := c D.prop P.prop
    obtain ⟨E,e,_⟩ := V.relativeDefFamily ⟨_,d⟩ ⟨_,p⟩
    exact ⟨⟨_,s E.prop⟩,e,fun y hy => Subtype.ext (ZFSet.ext fun z => (hy z).trans (e z).symm)⟩
  obtain ⟨E,hb,bound⟩ := W.relativeDefFamilyBound D P
  obtain ⟨s,hs⟩ := W.separation normal
    ⟨_,hb⟩ (m := 2) ![D,P] relativeDefMember.{u}
  have test (z : W.X) : z.val ∈ s.val ↔
      z.val ∈ E ∧ DefinableOver P.val D.val z.val :=
    (hs z).trans (and_congr_right fun _ => W.realize_relativeDefMember z D P)
  have spec (z : ZFSet.{u}) : z ∈ s.val ↔ DefinableOver P.val D.val z := by
    constructor
    · intro h
      exact ((test ⟨_,W.tr.mem_trans h s.property⟩).mp h).2
    · intro h
      have hz := bound z h
      exact (test ⟨_,W.tr.mem_trans hz hb⟩).mpr ⟨hz,h⟩
  exact ⟨s,spec,fun t ht => Subtype.ext (ZFSet.ext fun z => (ht z).trans (spec z).symm)⟩

/-- For an internal family s, both sides of the elementwise test have
support in X. On the right this follows from the uniform bound for D and P. -/
theorem relativeDefFamily_all (s D P : W.X) :
    (∀ z : W.X, z.val ∈ s.val ↔ DefinableOver P.val D.val z.val) ↔
      ∀ z : ZFSet.{u}, z ∈ s.val ↔ DefinableOver P.val D.val z := by
  refine ⟨?_,fun h z => h z.val⟩
  obtain ⟨_,hb,bound⟩ := W.relativeDefFamilyBound D P
  intro h z
  exact ⟨fun hz => (h ⟨_,W.tr.mem_trans hz s.property⟩).mp hz,
    fun hz => (h ⟨_,W.tr.mem_trans (bound z hz) hb⟩).mpr hz⟩

theorem realize_relativeDefFamilyFormula (s D P : W.X) :
    relativeDefFamilyFormula.{u}.Realize ![s,D,P] ↔
      ∀ z : ZFSet.{u}, z ∈ s.val ↔ DefinableOver P.val D.val z := by
  refine (realize_extensionFormula (n := 2) W relativeDefMember.{u} s ![D,P]).trans ?_
  refine Iff.trans ?_ (W.relativeDefFamily_all s D P)
  exact forall_congr' fun z => iff_congr Iff.rfl (W.realize_relativeDefMember z D P)

theorem unique_relativeDefFamilyFormula (D P : W.X) :
    ∃! s : W.X, relativeDefFamilyFormula.{u}.Realize ![s,D,P] := by
  obtain ⟨s,hs,uniq⟩ := W.relativeDefFamily D P
  exact ⟨s,(W.realize_relativeDefFamilyFormula s D P).mpr hs,
    fun t ht => uniq t ((W.realize_relativeDefFamilyFormula t D P).mp ht)⟩

end World
end Family

section History
open FirstOrder FirstOrder.Language Relative
attribute [local instance] structureOnX

namespace World
variable (W : World.{u})

/-- The limit guard checks nonemptiness and closure under successor.
It is applied only to elements of the ordinal domain. -/
def limitGuard (i : ZFSet.{u}) : Prop :=
  i ≠ ∅ ∧ ∀ j : W.X, j.val ∈ i → insert j.val j.val ∈ i

theorem below_succ {a : Ordinal.{u}} (ha : a < W.θ) : a+1 < W.θ :=
  W.lim.add_one_lt ha

theorem index_mem {a : Ordinal.{u}} (ha : a < W.θ) : a.toZFSet ∈ W.X :=
  (W.ord a).mpr ha

theorem limitGuard_iff {a : Ordinal.{u}} (ha : a < W.θ) :
    W.limitGuard a.toZFSet ↔ Order.IsSuccLimit a := by
  rw [limitGuard, Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
  have e : a.toZFSet = ∅ ↔ a = 0 := by
    rw [← Ordinal.toZFSet_zero, Ordinal.toZFSet_injective.eq_iff]
  refine and_congr (not_congr e) ?_
  constructor
  · intro f j hj
    have g := f ⟨_,W.index_mem (hj.trans ha)⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj)
    change insert j.toZFSet j.toZFSet ∈ a.toZFSet at g
    rw [← Ordinal.toZFSet_add_one, Ordinal.toZFSet_mem_toZFSet_iff] at g
    exact g
  · intro f j hj
    obtain ⟨t,ht,et⟩ := Ordinal.mem_toZFSet_iff.mp hj
    rw [← et,← Ordinal.toZFSet_add_one,Ordinal.toZFSet_mem_toZFSet_iff]
    exact f t ht

/-- The successor test is the three-variable Def family formula in X.
At a limit the quantifier over indices is restricted to the current cut. -/
def stepFor (h i : ZFSet.{u}) (y P : W.X) : Prop :=
  (i = ∅ ∧ y.val = ∅) ∨
  (∃ j v : W.X, j.val ∈ i ∧ i = insert j.val j.val ∧
    ZFSet.pair j.val v.val ∈ h ∧ relativeDefFamilyFormula.{u}.Realize ![y,v,P]) ∨
  (W.limitGuard i ∧ ∀ z : W.X, z.val ∈ y.val ↔
    ∃ j v : W.X, j.val ∈ i ∧ ZFSet.pair j.val v.val ∈ h ∧ z.val ∈ v.val)

/-- The first clause on entries excludes junk and off-domain rows.
The second requires a single value at every index, even at limit cuts. -/
def certificateFor (h d : ZFSet.{u}) (P : W.X) : Prop :=
  d.IsOrdinal ∧
  (∀ r : W.X, r.val ∈ h → ∃ i y : W.X, i.val ∈ d ∧ r.val = ZFSet.pair i.val y.val) ∧
  ∀ i : W.X, i.val ∈ d → ∃ y : W.X,
    (∀ z : W.X, ZFSet.pair i.val z.val ∈ h ↔ z.val = y.val) ∧ W.stepFor h i.val y P

def terminalCertFor (p i : ZFSet.{u}) (P : W.X) : Prop :=
  i.IsOrdinal ∧ ∃ g y : W.X, W.certificateFor g.val (insert i i) P ∧
    p = ZFSet.pair i y.val ∧ p ∈ g.val

end World

namespace DP
variable {I : Type} {h d i : Fn.{u} I}

theorem ordinal (hd : DF d) : DP (I := I) (fun W v => (d W v).IsOrdinal) := by
  apply DF.combine hd hd (fun _ _ x _ => x.IsOrdinal)
    (ordinalFormula.relabel (fun _ => .inr 0))
  intro W v w
  rw [Formula.realize_relabel]
  have e : (Sum.elim v w) ∘ (fun _ : Fin 1 => Sum.inr 0) = Fin.cons (w 0) Fin.elim0 := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  rw [e]
  exact realize_ordinalFormula W.A W.X W.tr (w 0)

theorem limitGuard (hi : DF i) : DP (I := I) (fun W v => W.limitGuard (i W v)) := by
  have j := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (hi.eq DF.zero).neg.and (((j.mem hi.up).imp ((j.ins j).mem hi.up)).all)

theorem stepFor (hh : DF h) (hi : DF i) (y p : I) :
    DP (I := I) (fun W v => W.stepFor (h W v) (i W v) (v y) (v p)) := by
  have hy := DF.var.{u} y
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have a := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have b := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  let args : Fin 3 → (I ⊕ Fin 1) ⊕ Fin 1 :=
    ![.inl (.inl y),.inr 0,.inl (.inl p)]
  have family : DP.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (fun _ v =>
      relativeDefFamilyFormula.{u}.Realize ![v (.inl (.inl y)),v (.inr 0),v (.inl (.inl p))]) := by
    refine ⟨relativeDefFamilyFormula.{u}.relabel args,fun W v => ?_⟩
    have e : v ∘ args = ![v (.inl (.inl y)),v (.inr 0),v (.inl (.inl p))] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => rw [Fin.eq_zero j]; rfl
    rw [Formula.realize_relabel,e]
  have zero := (hi.eq DF.zero).and (hy.eq DF.zero)
  have row := (x.up.pair a).mem hh.up.up
  have suc := ((x.up.mem hi.up.up).and
    ((hi.up.up.eq (x.up.ins x.up)).and (row.and family))).ex.ex
  have member := ((a.up.mem hi.up.up.up).and
    (((a.up.pair b).mem hh.up.up.up).and (x.up.up.mem b))).ex.ex
  have lim := (limitGuard hi).and (((x.mem hy.up).iff member).all)
  exact zero.or (suc.or lim)

theorem certificateFor (hh : DF h) (hd : DF d) (p : I) :
    DP (I := I) (fun W v => W.certificateFor (h W v) (d W v) (v p)) := by
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have z := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have pairs := ((x.mem hh.up).imp
    (((y.up.mem hd.up.up.up).and (x.up.up.eq (y.up.pair z))).ex.ex)).all
  have single := (((x.up.up.pair z).mem hh.up.up.up).iff (z.eq y.up)).all
  have rule := stepFor hh.up.up x.up (.inr 0) (.inl (.inl p))
  have total := ((x.mem hd.up).imp ((single.and rule).ex)).all
  exact (ordinal hd).and (pairs.and total)

theorem terminalCertFor (hr : DF h) (hi : DF i) (p : I) :
    DP (I := I) (fun W v => W.terminalCertFor (h W v) (i W v) (v p)) := by
  have g := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have y := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have cert := certificateFor g (hi.ins hi).up.up (.inl (.inl p))
  exact (ordinal hi).and ((cert.and
    ((hr.up.up.eq (hi.up.up.pair y)).and (hr.up.up.mem g))).ex.ex)

end DP

/-- Arguments are graph, exclusive ordinal cut and predicate. -/
def historyFor : language.Formula (Fin 3) :=
  (DP.certificateFor (DF.var.{u} (I := Fin 3) 0) (DF.var 1) 2).choose

/-- Arguments are output pair, final index and predicate. -/
def terminalFor : language.Formula (Fin 3) :=
  (DP.terminalCertFor (DF.var.{u} (I := Fin 3) 0) (DF.var 1) 2).choose

namespace World
variable (W : World.{u}) (P : W.X) {a b : Ordinal.{u}} {h : ZFSet.{u}}

theorem realize_historyFor (g d : W.X) :
    historyFor.{u}.Realize ![g,d,P] ↔ W.certificateFor g.val d.val P :=
  (DP.certificateFor (DF.var.{u} (I := Fin 3) 0) (DF.var 1) 2).choose_spec W ![g,d,P]

theorem realize_terminalFor (p i : W.X) :
    terminalFor.{u}.Realize ![p,i,P] ↔ W.terminalCertFor p.val i.val P :=
  (DP.terminalCertFor (DF.var.{u} (I := Fin 3) 0) (DF.var 1) 2).choose_spec W ![p,i,P]

/-- An external specification over all sets, including non-pairs. -/
def rowsFor (g : ZFSet.{u}) (d : Ordinal.{u}) : Prop :=
  ∀ p : ZFSet.{u}, p ∈ g ↔ ∃ i < d, p = ZFSet.pair i.toZFSet (W.level P.val i)

theorem rowsFor_pair (e : W.rowsFor P h a) (j : Ordinal.{u}) (y : ZFSet.{u}) :
    ZFSet.pair j.toZFSet y ∈ h ↔ j < a ∧ y = W.level P.val j := by
  rw [e]
  constructor
  · rintro ⟨i,hi,t⟩
    obtain ⟨u,v⟩ := ZFSet.pair_inj.mp t
    obtain rfl := Ordinal.toZFSet_injective u
    exact ⟨hi,v⟩
  · rintro ⟨hj,rfl⟩
    exact ⟨_,hj,rfl⟩

/-- Earlier rows give actual witnesses inside X by transitivity. At the
current index neither membership of the target stage in X nor existence
of a candidate value is needed for the comparison. -/
theorem stepFor_iff (g : W.X) (ha : a < W.θ)
    (prev : ∀ j < a, ∀ v : ZFSet.{u},
      ZFSet.pair j.toZFSet v ∈ g.val ↔ v = W.level P.val j) (y : W.X) :
    W.stepFor g.val a.toZFSet y P ↔ y.val = W.level P.val a := by
  have earlier {j : Ordinal.{u}} (hj : j < a) : W.level P.val j ∈ W.X :=
    (W.coords (W.tr.mem_trans ((prev j hj _).mpr rfl) g.property)).2
  have lim (hl : Order.IsSuccLimit a) (z : ZFSet.{u}) :
      (∃ j v : W.X, j.val ∈ a.toZFSet ∧ ZFSet.pair j.val v.val ∈ g.val ∧ z ∈ v.val) ↔
        z ∈ W.level P.val a := by
    rw [W.H.limit_iff P.val hl]
    constructor
    · rintro ⟨j,v,hj,hv,hz⟩
      obtain ⟨b,hb,e⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← e] at hv
      exact ⟨b,hb,(prev b hb _).mp hv ▸ hz⟩
    · rintro ⟨b,hb,hz⟩
      exact ⟨⟨_,W.index_mem (hb.trans ha)⟩,⟨_,earlier hb⟩,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,(prev b hb _).mpr rfl,hz⟩
  constructor
  · rintro (⟨hz,hy⟩ | ⟨j,v,hj,e,hv,hf⟩ | ⟨hl,t⟩)
    · have eq : a = 0 := Ordinal.toZFSet_injective (hz.trans Ordinal.toZFSet_zero.symm)
      rw [eq,W.H.zero,hy]
    · obtain ⟨b,hb,r⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← r,← Ordinal.toZFSet_add_one] at e
      rw [← r] at hv
      have family := (W.realize_relativeDefFamilyFormula y v P).mp hf
      apply ZFSet.ext
      intro z
      rw [family z,(prev b hb _).mp hv,Ordinal.toZFSet_injective e,W.H.succ]
    · have eq := lim ((W.limitGuard_iff ha).mp hl)
      apply ZFSet.ext
      intro z
      rw [← eq z]
      constructor
      · intro hm
        exact (t ⟨_,W.tr.mem_trans hm y.property⟩).mp hm
      · rintro ⟨j,v,hj,hv,hm⟩
        exact (t ⟨_,W.tr.mem_trans hm v.property⟩).mpr ⟨j,v,hj,hv,hm⟩
  · intro hy
    rcases Relative.Internal.World.stage_cases a with rfl | ⟨b,rfl⟩ | hl
    · exact .inl ⟨Ordinal.toZFSet_zero,hy.trans (W.H.zero _)⟩
    · have hb : b < b+1 := Order.lt_succ b
      let v : W.X := ⟨_,earlier hb⟩
      refine .inr (.inl ⟨⟨_,W.index_mem (hb.trans ha)⟩,v,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,Ordinal.toZFSet_add_one b,
        (prev b hb _).mpr rfl,(W.realize_relativeDefFamilyFormula y v P).mpr ?_⟩)
      intro z
      rw [hy]
      exact W.H.succ P.val b z
    · refine .inr (.inr ⟨(W.limitGuard_iff ha).mpr hl,?_⟩)
      intro z
      rw [hy,lim hl]

/-- Soundness at a row, before constructing a single certificate. An
arbitrary proposed external value is internal as soon as its pair occurs. -/
theorem certificateFor_at (g : W.X) (ha : a < W.θ)
    (t : W.certificateFor g.val a.toZFSet P) :
    ∀ b < a, ∀ y : ZFSet.{u}, ZFSet.pair b.toZFSet y ∈ g.val ↔ y = W.level P.val b := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro hb y
    have h' := hb.trans ha
    obtain ⟨v,f,r⟩ := t.2.2 ⟨_,W.index_mem h'⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
    have e := (W.stepFor_iff P g h' (fun j hj => ih j hj (hj.trans hb)) v).mp r
    constructor
    · intro hy
      have hw := (W.coords (W.tr.mem_trans hy g.property)).2
      exact ((f ⟨_,hw⟩).mp hy).trans e
    · intro hy
      rw [hy,← e]
      exact (f v).mpr rfl

theorem certificateFor_iff (g : W.X) (ha : a < W.θ) :
    W.certificateFor g.val a.toZFSet P ↔ W.rowsFor P g.val a := by
  constructor
  · intro t p
    have f := W.certificateFor_at P g ha t
    constructor
    · intro hp
      obtain ⟨j,y,hj,e⟩ := t.2.1 ⟨_,W.tr.mem_trans hp g.property⟩ hp
      change p = ZFSet.pair j.val y.val at e
      obtain ⟨b,hb,r⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← r] at e
      have eq := (f b hb y.val).mp (e ▸ hp)
      exact ⟨b,hb,e.trans (congrArg (ZFSet.pair b.toZFSet) eq)⟩
    · rintro ⟨b,hb,rfl⟩
      exact (f b hb _).mpr rfl
  · intro e
    have val {b : Ordinal.{u}} (hb : b < a) : W.level P.val b ∈ W.X :=
      (W.coords (W.tr.mem_trans ((e _).mpr ⟨b,hb,rfl⟩) g.property)).2
    have f (j : Ordinal.{u}) (hj : j < a) (z : ZFSet.{u}) :=
      (W.rowsFor_pair P e j z).trans (and_iff_right hj)
    refine ⟨ZFSet.isOrdinal_toZFSet a,?_,?_⟩
    · intro r hr
      obtain ⟨b,hb,hp⟩ := (e r.val).mp hr
      exact ⟨⟨_,W.index_mem (hb.trans ha)⟩,⟨_,val hb⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,hp⟩
    · intro i hi
      obtain ⟨b,hb,r⟩ := Ordinal.mem_toZFSet_iff.mp hi
      rw [← r]
      let y : W.X := ⟨_,val hb⟩
      exact ⟨y,fun z => f b hb z.val,
        (W.stepFor_iff P g (hb.trans ha) (fun j hj => f j (hj.trans hb)) y).mpr rfl⟩

theorem historyFor_iff (g d : W.X) :
    historyFor.{u}.Realize ![g,d,P] ↔
      ∃ a < W.θ, d.val = a.toZFSet ∧ W.rowsFor P g.val a := by
  rw [W.realize_historyFor]
  constructor
  · intro t
    have eq := t.1.toZFSet_rank_eq
    have ha : d.val.rank < W.θ :=
      (W.ord _).mp (eq.symm ▸ d.property)
    exact ⟨_,ha,eq.symm,(W.certificateFor_iff P g ha).mp (eq.symm ▸ t)⟩
  · rintro ⟨a,ha,eq,h⟩
    rw [eq]
    exact (W.certificateFor_iff P g ha).mpr h

theorem historyFor_unique {g t d : W.X}
    (hg : historyFor.{u}.Realize ![g,d,P]) (ht : historyFor.{u}.Realize ![t,d,P]) :
    g = t := by
  obtain ⟨a,_,ha,s⟩ := (W.historyFor_iff P _ _).mp hg
  obtain ⟨b,_,hb,u⟩ := (W.historyFor_iff P _ _).mp ht
  obtain rfl := Ordinal.toZFSet_injective (ha.symm.trans hb)
  exact Subtype.ext (ZFSet.ext fun p => (s p).trans (u p).symm)

/-- Terminal-pair soundness does not use any existence theorem. -/
theorem terminalFor_sound (ha : a < W.θ) {p : ZFSet.{u}}
    (hp : W.terminalCertFor p a.toZFSet P) :
    p = ZFSet.pair a.toZFSet (W.level P.val a) := by
  obtain ⟨_,g,y,t,rfl,r⟩ := hp
  rw [← Ordinal.toZFSet_add_one] at t
  have e := W.certificateFor_at P g (W.below_succ ha) t a (Order.lt_succ a) y.val
  exact congrArg (ZFSet.pair a.toZFSet) (e.mp r)

/-- A history through a contains its terminal pair. This yields both
an actual internal output and uniqueness against all other histories. -/
theorem terminalFor_unique_of_rows (ha : a < W.θ) (g : W.X)
    (e : W.rowsFor P g.val (a+1)) (i : W.X) (hi : a.toZFSet = i.val) :
    ∃! p : W.X, terminalFor.{u}.Realize ![p,i,P] := by
  have row := (e (ZFSet.pair a.toZFSet (W.level P.val a))).mpr ⟨a,Order.lt_succ _,rfl⟩
  have hp := W.tr.mem_trans row g.property
  refine ⟨⟨_,hp⟩,?_,?_⟩
  · apply (W.realize_terminalFor P _ i).mpr
    rw [← hi]
    refine ⟨ZFSet.isOrdinal_toZFSet a,g,⟨_,(W.coords hp).2⟩,?_,rfl,row⟩
    rw [← Ordinal.toZFSet_add_one]
    exact (W.certificateFor_iff P g (W.below_succ ha)).mpr e
  · intro p t
    have c := (W.realize_terminalFor P p i).mp t
    rw [← hi] at c
    exact Subtype.ext (W.terminalFor_sound P ha c)

/-- Apply actual functional Replacement on a with the single parameter P.
Each input is covered by a shorter through-history. -/
theorem collectFor (normal : Normal W.X W.tr) (ha : a < W.θ)
    (prior : ∀ b < a, ∃ g : W.X, W.rowsFor P g.val (b+1)) :
    ∃ g : W.X, W.rowsFor P g.val a := by
  let d : W.X := ⟨_,W.index_mem ha⟩
  have total (i : W.X) (hi : i.val ∈ d.val) :
      ∃! p : W.X, terminalFor.{u}.Realize ![p,i,P] := by
    obtain ⟨b,hb,hbi⟩ := Ordinal.mem_toZFSet_iff.mp hi
    obtain ⟨g,t⟩ := prior b hb
    exact W.terminalFor_unique_of_rows P (hb.trans ha) g t i hbi
  obtain ⟨s,hs⟩ := W.functional_replacement normal d
    (m := 1) ![P] terminalFor.{u} total
  refine ⟨s,fun p => ?_⟩
  constructor
  · intro hp
    let z : W.X := ⟨p,W.tr.mem_trans hp s.property⟩
    obtain ⟨i,hi,ht⟩ := (hs z).mp hp
    obtain ⟨b,hb,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
    have t := (W.realize_terminalFor P z i).mp ht
    rw [← e] at t
    exact ⟨b,hb,W.terminalFor_sound P (hb.trans ha) t⟩
  · rintro ⟨b,hb,rfl⟩
    let i : W.X := ⟨_,W.index_mem (hb.trans ha)⟩
    have hi : i.val ∈ d.val := Ordinal.toZFSet_mem_toZFSet_iff.mpr hb
    obtain ⟨q,hq,_⟩ := total i hi
    have eq := W.terminalFor_sound P (hb.trans ha) ((W.realize_terminalFor P q i).mp hq)
    rw [← eq]
    exact (hs q).mpr ⟨i,hi,hq⟩

end World

/-- The second coordinate of an entry, with arguments value and graph. -/
theorem rangeEntry_def : DP.{u} (I := Fin 2) (fun W v =>
    ∃ j : W.X, ZFSet.pair j.val (v 0).val ∈ (v 1).val) := by
  have j := DF.var.{u} (I := Fin 2 ⊕ Fin 1) (.inr 0)
  exact ((j.pair (DF.var 0).up).mem (DF.var 1).up).ex

namespace World
variable (W : World.{u}) (P : W.X) {a b : Ordinal.{u}} {h : ZFSet.{u}}

/-- Every value lies in the double union of the Kuratowski graph.
Separate there and recover the range over all external sets. -/
theorem historyRange (normal : Normal W.X W.tr) (g : W.X) :
    ∃ r : W.X, ∀ y : ZFSet.{u}, y ∈ r.val ↔ ∃ j : ZFSet.{u}, ZFSet.pair j y ∈ g.val := by
  have bound := W.big (W.big g.property)
  obtain ⟨φ,test⟩ := rangeEntry_def.{u}
  obtain ⟨r,hr⟩ := W.separation normal
    ⟨_,bound⟩ (m := 1) ![g] φ
  refine ⟨r,fun y => ?_⟩
  constructor
  · intro hy
    let v : W.X := ⟨_,W.tr.mem_trans hy r.property⟩
    obtain ⟨j,hj⟩ := (test W ![v,g]).mp ((hr v).mp hy).2
    exact ⟨j.val,hj⟩
  · rintro ⟨j,hj⟩
    have hy : y ∈ ZFSet.sUnion (ZFSet.sUnion g.val) := by
      refine ZFSet.mem_sUnion.mpr ⟨({j,y} : ZFSet),?_,ZFSet.mem_pair.mpr (.inr rfl)⟩
      exact ZFSet.mem_sUnion.mpr ⟨_,hj,ZFSet.mem_pair.mpr (.inr rfl)⟩
    let v : W.X := ⟨_,W.tr.mem_trans hy bound⟩
    have h := W.coords (W.tr.mem_trans hj g.property)
    exact (hr v).mpr ⟨hy,(test W ![v,g]).mpr ⟨⟨_,h.1⟩,hj⟩⟩

/-- Construct the next value from an internal graph strictly below a.
At a successor, use the actual whole family for the previous row.
At a limit, take the union of the separated range. -/
theorem nextFor_mem (normal : Normal W.X W.tr) (g : W.X) (e : W.rowsFor P g.val a) :
    W.level P.val a ∈ W.X := by
  rcases Relative.Internal.World.stage_cases a with rfl | ⟨b,rfl⟩ | hl
  · rw [W.H.zero]
    exact W.empty
  · have row := (e (ZFSet.pair b.toZFSet (W.level P.val b))).mpr ⟨b,Order.lt_succ _,rfl⟩
    let D : W.X := ⟨_,(W.coords (W.tr.mem_trans row g.property)).2⟩
    obtain ⟨s,hs,_⟩ := W.relativeDefFamily D P
    have eq : s.val = W.level P.val (b+1) :=
      ZFSet.ext fun z => (hs z).trans (W.H.succ P.val b z).symm
    exact eq ▸ s.property
  · obtain ⟨r,hr⟩ := W.historyRange normal g
    have eq : ZFSet.sUnion r.val = W.level P.val a := by
      apply ZFSet.ext
      intro z
      rw [ZFSet.mem_sUnion,W.H.limit_iff P.val hl]
      constructor
      · rintro ⟨v,hv,hz⟩
        obtain ⟨j,hj⟩ := (hr v).mp hv
        obtain ⟨b,hb,t⟩ := (e _).mp hj
        exact ⟨b,hb,(ZFSet.pair_inj.mp t).2 ▸ hz⟩
      · rintro ⟨b,hb,hz⟩
        exact ⟨_,(hr _).mpr ⟨_,(e _).mpr ⟨b,hb,rfl⟩⟩,hz⟩
    exact eq ▸ W.big r.property

theorem rowsFor_append (e : W.rowsFor P h a) :
    W.rowsFor P (insert (ZFSet.pair a.toZFSet (W.level P.val a)) h) (a+1) := by
  intro p
  rw [ZFSet.mem_insert_iff,e p]
  constructor
  · rintro (rfl | ⟨b,hb,rfl⟩)
    · exact ⟨a,Order.lt_succ _,rfl⟩
    · exact ⟨b,hb.trans (Order.lt_succ _),rfl⟩
  · rintro ⟨b,hb,rfl⟩
    rcases (Order.lt_succ_iff.mp hb).eq_or_lt with rfl | t
    · exact .inl rfl
    · exact .inr ⟨b,t,rfl⟩

/-- Simultaneously build the strict prefix, its next value and the graph
through the new index. Only shorter through-graphs enter Replacement. -/
theorem boundedFor (ha : a < W.θ) :
    (∃ g : W.X, W.rowsFor P g.val a) ∧ W.level P.val a ∈ W.X ∧
      ∃ t : W.X, W.rowsFor P t.val (a+1) := by
  rcases W.cover with c | normal
  · obtain ⟨V,s,p,_,eθ,el⟩ := c P.prop P.prop
    have ha' : a < V.θ := by rwa [eθ]
    obtain ⟨⟨g,hg⟩,z,⟨t,ht⟩⟩ := V.boundedFor ⟨_,p⟩ ha'
    unfold Inner.World.rowsFor at hg ht
    rw [el] at hg ht z
    exact ⟨⟨⟨_,s g.prop⟩,hg⟩,s z,⟨⟨_,s t.prop⟩,ht⟩⟩
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨g,e⟩ := W.collectFor P normal ha fun b hb => (ih b hb (hb.trans ha)).2.2
    have value := W.nextFor_mem P normal g e
    have term := W.pair (W.index_mem ha) value
    exact ⟨⟨g,e⟩,value,⟨_,W.ins term g.property⟩,W.rowsFor_append P e⟩

/-- The domain is exactly the supplied ordinal. A nonordinal admits no
certificate, and the empty ordinal forces the empty graph. -/
theorem historyFor_exists_unique (d : W.X) :
    (∃! g : W.X, historyFor.{u}.Realize ![g,d,P]) ↔ d.val.IsOrdinal := by
  constructor
  · rintro ⟨g,hg,_⟩
    exact ((W.realize_historyFor P _ _).mp hg).1
  · intro ho
    have eq := ho.toZFSet_rank_eq
    have hd : d.val.rank < W.θ :=
      (W.ord _).mp (eq.symm ▸ d.property)
    obtain ⟨g,t⟩ := (W.boundedFor P hd).1
    have h := (W.historyFor_iff P g d).mpr ⟨_,hd,eq.symm,t⟩
    exact ⟨g,h,fun _ u => W.historyFor_unique P u h⟩

theorem historyFor_empty (g : W.X) :
    historyFor.{u}.Realize ![g,⟨_,W.empty⟩,P] ↔ g.val = ∅ := by
  rw [W.realize_historyFor]
  change W.certificateFor g.val ∅ P ↔ _
  have hz : (0 : Ordinal.{u}) < W.θ := by
    rw [← W.ord,Ordinal.toZFSet_zero]
    exact W.empty
  rw [← Ordinal.toZFSet_zero,W.certificateFor_iff P g hz]
  simp [rowsFor,ZFSet.eq_empty]

theorem terminalFor_iff (p i : W.X) :
    terminalFor.{u}.Realize ![p,i,P] ↔ ∃ a < W.θ, i.val = a.toZFSet ∧
      p.val = ZFSet.pair a.toZFSet (W.level P.val a) := by
  constructor
  · intro hp
    have t := (W.realize_terminalFor P p i).mp hp
    have eq := t.1.toZFSet_rank_eq
    have hi : i.val.rank < W.θ :=
      (W.ord _).mp (eq.symm ▸ i.property)
    exact ⟨_,hi,eq.symm,W.terminalFor_sound P hi (eq.symm ▸ t)⟩
  · rintro ⟨a,ha,hi,hp⟩
    obtain ⟨g,e⟩ := (W.boundedFor P ha).2.2
    obtain ⟨q,t,_⟩ := W.terminalFor_unique_of_rows P ha g e i hi.symm
    have h := (W.realize_terminalFor P q i).mp t
    rw [hi] at h
    have eq : p = q := Subtype.ext (hp.trans (W.terminalFor_sound P ha h).symm)
    exact eq.symm ▸ t

end World
end History

open FirstOrder FirstOrder.Language Relative Mark
open Relative.Internal (map_one map_two map_three)
attribute [local instance] structureOnX

/-- At [z,a,P], quantify the Kuratowski pair (a,z) and ask whether it is
the terminal pair of a bounded history for P through a. -/
def stageValueFor : language.Formula (Fin 3) :=
  let pair := (DF.var.{u} (I := Fin 3) 1).pair (DF.var 0)
  let args : Fin 3 → Fin 3 ⊕ Fin 1 := ![.inr 0,.inl 1,.inl 2]
  (pair.2.choose ⊓ terminalFor.{u}.relabel args).iExs (Fin 1)

/-- At [y,a,P], ask for the stage value z and require y ∈ z. -/
def stageMemberFor : language.Formula (Fin 3) :=
  let args : Fin 3 → Fin 3 ⊕ Fin 1 := ![.inr 0,.inl 1,.inl 2]
  let mem : language.Formula (Fin 3 ⊕ Fin 1) :=
    Relations.formula₂ Rel.mem (.var (.inl 0)) (.var (.inr 0))
  (stageValueFor.{u}.relabel args ⊓ mem).iExs (Fin 1)

/-- At [y,P], the terminal test also guards the quantified ordinal. -/
def classFor : language.Formula (Fin 2) :=
  existsSecond (n := 1) stageMemberFor.{u}

theorem realize_classFor {M : Type*} [language.Structure M] (y P : M) :
    classFor.{u}.Realize ![y,P] ↔ ∃ a : M, stageMemberFor.{u}.Realize ![y,a,P] :=
  realize_existsSecond (n := 1) stageMemberFor.{u} y ![P]

namespace World
variable (W : World.{u})

theorem stageValueFor_iff (z a P : W.X) :
    stageValueFor.{u}.Realize ![z,a,P] ↔
      ∃ b < W.θ, a.val = b.toZFSet ∧ z.val = W.level P.val b := by
  have pair := (DF.var.{u} (I := Fin 3) 1).pair (DF.var 0)
  have test : stageValueFor.{u}.Realize ![z,a,P] ↔
      ∃ p : W.X, p.val = ZFSet.pair a.val z.val ∧ terminalFor.{u}.Realize ![p,a,P] := by
    rw [stageValueFor,Formula.realize_iExs]
    simp only [Formula.realize_inf,Formula.realize_relabel,map_three,pair.2.choose_spec]
    exact ⟨fun ⟨v,h⟩ => ⟨v 0,h⟩,fun ⟨p,h⟩ => ⟨fun _ => p,h⟩⟩
  rw [test]
  constructor
  · rintro ⟨p,hp,t⟩
    obtain ⟨b,hb,ha,e⟩ := (W.terminalFor_iff P p a).mp t
    exact ⟨b,hb,ha,(ZFSet.pair_inj.mp (hp.symm.trans e)).2⟩
  · rintro ⟨b,hb,ha,hz⟩
    let p : W.X := ⟨_,W.pair a.property z.property⟩
    exact ⟨p,rfl,(W.terminalFor_iff P p a).mpr ⟨b,hb,ha,ZFSet.pair_inj.mpr ⟨ha,hz⟩⟩⟩

theorem stageMemberFor_iff (y a P : W.X) :
    stageMemberFor.{u}.Realize ![y,a,P] ↔
      ∃ b < W.θ, a.val = b.toZFSet ∧ y.val ∈ W.level P.val b := by
  have test : stageMemberFor.{u}.Realize ![y,a,P] ↔
      ∃ z : W.X, stageValueFor.{u}.Realize ![z,a,P] ∧ y.val ∈ z.val := by
    rw [stageMemberFor,Formula.realize_iExs]
    simp only [Formula.realize_inf,Formula.realize_relabel,map_three,Formula.realize_rel₂]
    exact ⟨fun ⟨v,h⟩ => ⟨v 0,h⟩,fun ⟨z,h⟩ => ⟨fun _ => z,h⟩⟩
  rw [test]
  constructor
  · rintro ⟨z,hz,hy⟩
    obtain ⟨b,hb,e,r⟩ := (W.stageValueFor_iff z a P).mp hz
    exact ⟨b,hb,e,r ▸ hy⟩
  · rintro ⟨b,hb,e,hy⟩
    let z : W.X := ⟨_,(W.boundedFor P hb).2.1⟩
    exact ⟨z,(W.stageValueFor_iff z a P).mpr ⟨b,hb,e,rfl⟩,hy⟩

theorem classFor_iff (y P : W.X) :
    classFor.{u}.Realize ![y,P] ↔ y.val ∈ W.level P.val W.θ := by
  rw [realize_classFor,W.H.limit_iff P.val W.lim]
  constructor
  · rintro ⟨a,t⟩
    obtain ⟨b,hb,_,hy⟩ := (W.stageMemberFor_iff y a P).mp t
    exact ⟨b,hb,hy⟩
  · rintro ⟨b,hb,hy⟩
    exact ⟨⟨_,W.index_mem hb⟩,(W.stageMemberFor_iff _ _ _).mpr ⟨b,hb,rfl,hy⟩⟩

theorem classFor_subset (P : W.X) : W.level P.val W.θ ⊆ W.X := by
  intro y hy
  obtain ⟨b,hb,h⟩ :=
    (W.H.limit_iff P.val W.lim y).mp hy
  exact W.tr.mem_trans h (W.boundedFor P hb).2.1

end World
end IU.CardinalFoundation.Survival.Ambient
