import IUActualSurvivalBridge

/-! Uniform membership formulas over a transitive universe with ordinal
height. The extra unary symbol is interpreted by the empty set. -/

noncomputable section
namespace IU.CardinalFoundation.Survival.Frame
open FirstOrder FirstOrder.Language Relative IUActualGroundForcing
open scoped Ordinal
universe u

structure World where
  X : ZFSet.{u}
  θ : Ordinal.{u}
  tr : X.IsTransitive
  ord : ∀ a : Ordinal.{u}, a.toZFSet ∈ X ↔ a < θ
  omega_mem : (ω : Ordinal.{u}).toZFSet ∈ X
  base : GroundBase X

namespace World
variable (W : World.{u}) {x y : ZFSet.{u}}

theorem pair (hx : x ∈ W.X) (hy : y ∈ W.X) : ZFSet.pair x y ∈ W.X :=
  W.base.pair hx hy

theorem ins (hx : x ∈ W.X) (hy : y ∈ W.X) : insert x y ∈ W.X := by
  convert W.base.union (W.base.singleton hx) hy using 1
  ext z
  rw [ZFSet.mem_insert_iff,ZFSet.mem_union,ZFSet.mem_singleton]

theorem empty : (∅ : ZFSet) ∈ W.X := by
  rw [← Ordinal.toZFSet_zero]
  exact W.tr.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos) W.omega_mem

theorem coords (h : ZFSet.pair x y ∈ W.X) : x ∈ W.X ∧ y ∈ W.X := by
  have hxy : ({x,y} : ZFSet) ∈ W.X := W.tr.mem_trans (ZFSet.mem_pair.mpr (.inr rfl)) h
  exact ⟨W.tr.mem_trans (ZFSet.mem_pair.mpr (.inl rfl)) hxy,
    W.tr.mem_trans (ZFSet.mem_pair.mpr (.inr rfl)) hxy⟩

theorem rank_lt (x : W.X) (ho : x.val.IsOrdinal) : x.val.rank < W.θ :=
  (W.ord _).mp (by rw [ho.toZFSet_rank_eq]; exact x.prop)

end World

abbrev interpretation (W : World.{u}) : language.Structure ↥W.X := structureOn ∅ W.X
attribute [local instance] interpretation

abbrev Val (I : Type) (W : World.{u}) := I → ↥W.X
abbrev Fn (I : Type) := ∀ W : World.{u}, Val I W → ZFSet.{u}
abbrev Pr (I : Type) := ∀ W : World.{u}, Val I W → Prop

variable {I J : Type} {f g : Fn.{u} I} {P Q : Pr.{u} I}

def DP (P : Pr.{u} I) : Prop :=
  ∃ φ : language.Formula I, ∀ (W : World.{u}) (v : Val I W),
    @Formula.Realize language _ (structureOn ∅ W.X) _ φ v ↔ P W v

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
      @Formula.Realize language _ (structureOn ∅ W.X) _ θ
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

theorem upair (hf : DF f) (hg : DF g) :
    DF (I := I) (fun W v => ({f W v, g W v} : ZFSet)) := by
  apply ext (fun W v => W.base.upair (hf.1 W v) (hg.1 W v))
  have x := var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((x.eq hf.up).or (x.eq hg.up)).congr (fun _ _ => ZFSet.mem_pair.symm)

theorem pair (hf : DF f) (hg : DF g) :
    DF (I := I) (fun W v => ZFSet.pair (f W v) (g W v)) := by
  have h : DF (I := I) (fun W v => ({f W v} : ZFSet)) := by
    simpa only [ZFSet.pair_eq_singleton] using hf.upair hf
  exact h.upair (hf.upair hg)
end DF

namespace DP

theorem re (hp : DP P) (ρ : I → J) :
    DP (I := J) (fun W v => P W (v ∘ ρ)) := by
  obtain ⟨φ,hφ⟩ := hp
  refine ⟨φ.relabel ρ, fun W v => ?_⟩
  rw [Formula.realize_relabel,hφ]

theorem allM (B : ∀ W : World.{u}, Val I W → ZFSet.{u} → Prop)
    (hp : DP (I := I ⊕ Fin 1) (fun W v => B W (v ∘ Sum.inl) (v (.inr 0)).val)) :
    DP (I := I) (fun W v => ∀ x ∈ W.X, B W v x) :=
  hp.all.congr fun _ _ => ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h x.val x.prop⟩

theorem exM (B : ∀ W : World.{u}, Val I W → ZFSet.{u} → Prop)
    (hp : DP (I := I ⊕ Fin 1) (fun W v => B W (v ∘ Sum.inl) (v (.inr 0)).val)) :
    DP (I := I) (fun W v => ∃ x ∈ W.X, B W v x) :=
  hp.ex.congr fun _ _ => ⟨fun ⟨x,h⟩ => ⟨x.val,x.prop,h⟩,fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩⟩

theorem ball (hf : DF f) (B : ∀ W : World.{u}, Val I W → ZFSet.{u} → Prop)
    (hp : DP (I := I ⊕ Fin 1) (fun W v => B W (v ∘ Sum.inl) (v (.inr 0)).val)) :
    DP (I := I) (fun W v => ∀ x ∈ f W v, B W v x) :=
  (((DF.var (I := I ⊕ Fin 1) (.inr 0)).mem hf.up).imp hp).all.congr fun W v =>
    ⟨fun h x hx => h ⟨x,W.tr.mem_trans hx (hf.1 W v)⟩ hx,fun h x => h x.val⟩

theorem bex (hf : DF f) (B : ∀ W : World.{u}, Val I W → ZFSet.{u} → Prop)
    (hp : DP (I := I ⊕ Fin 1) (fun W v => B W (v ∘ Sum.inl) (v (.inr 0)).val)) :
    DP (I := I) (fun W v => ∃ x ∈ f W v, B W v x) :=
  (((DF.var (I := I ⊕ Fin 1) (.inr 0)).mem hf.up).and hp).ex.congr fun W v =>
    ⟨fun ⟨x,h⟩ => ⟨x.val,h⟩,fun ⟨x,hx,h⟩ => ⟨⟨x,W.tr.mem_trans hx (hf.1 W v)⟩,hx,h⟩⟩
end DP

/-- A class test can be used after arbitrary changes of the free-variable
context. The class itself is never required as a set parameter. -/
abbrev ClassTest (C : ∀ W : World.{u}, Val I W → ZFSet.{u} → Prop) : Prop :=
  ∀ {J : Type} (ρ : I → J) (i : J),
    DP (I := J) (fun W v => C W (v ∘ ρ) (v i).val)

namespace DF

theorem zero : DF.{u} (I := I) (fun _ _ => ∅) := by
  apply ext (fun W _ => W.empty)
  have x := var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (x.eq x).neg.congr fun W v => by simp

theorem ins (hf : DF f) (hg : DF g) :
    DF (I := I) (fun W v => insert (f W v) (g W v)) := by
  apply ext (fun W v => W.ins (hf.1 W v) (hg.1 W v))
  have x := var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((x.eq hf.up).or (x.mem hg.up)).congr (fun _ _ => ZFSet.mem_insert_iff.symm)

theorem subset (hf : DF f) (hg : DF g) : DP (I := I) (fun W v => f W v ⊆ g W v) := by
  apply (DP.ball hf (fun W v z => z ∈ g W v)
    ((DF.var (.inr 0)).mem hg.up)).congr
  exact fun _ _ => ⟨fun h _ => h _,fun h _ h' => h h'⟩

theorem ordinal (hf : DF f) : DP (I := I) (fun W v => (f W v).IsOrdinal) := by
  apply combine hf hf (fun _ _ x _ => x.IsOrdinal)
    (ordinalFormula.relabel (fun _ => .inr 0))
  intro W v w
  rw [Formula.realize_relabel]
  have e : (Sum.elim v w) ∘ (fun _ : Fin 1 => Sum.inr 0) = Fin.cons (w 0) Fin.elim0 := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  rw [e]
  exact realize_ordinalFormula ∅ W.X W.tr (w 0)

end DF

end IU.CardinalFoundation.Survival.Frame
