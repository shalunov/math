import TreeBasis
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

open Fragment

/-- Operations in a transitive candidate. The existential quantifier for
partial graphs in Place ranges over U. The last field is graph Replacement
only on an already specified domain, with pointwise uniqueness required. -/
structure Basis (V : ZFCModel.{0}) (U : V.obj) : Prop where
  transitive : V.isTrans U
  omega : V.mem V.omega U
  ordered : ∀ {a b}, V.mem a U → V.mem b U → V.mem (V.ordered a b) U
  adjoin : ∀ {a b}, V.mem a U → V.mem b U → V.mem (V.adjoin a b) U
  diff : ∀ {a b}, V.mem a U → V.mem b U →
    ∃ r, V.mem r U ∧ ∀ i, V.mem i r ↔ V.mem i a ∧ ¬ V.mem i b
  choice : ∀ {a e}, V.mem a U → V.mem e U →
    (∀ i, V.mem i a → ∃ j, V.mem j a ∧ V.atPair e i j) →
    ∃ f, V.mem f U ∧ V.Map f a a ∧ ∀ i, V.mem i a → V.atPair e i (V.app f i)
  iterate : ∀ {a f x}, V.mem a U → V.mem f U → V.Map f a a → V.mem x a →
    ∃ b, V.mem b U ∧ V.Map b V.omega a ∧ V.Runs f b x
  fiber : ∀ {t e f x}, V.mem t U → V.mem e U → V.mem f U → V.mem x t →
    ∃ y, V.mem y U ∧ Section V t e f x y
  domain : ∀ {t e}, V.mem t U → V.mem e U → ∃ a, V.mem a U ∧ Available V U t e a
  replace : ∀ {a t e}, V.mem a U → V.mem t U → V.mem e U →
    (∀ i, V.mem i a → ∃ y, Place V U t e i y ∧ ∀ z, Place V U t e i z → z = y) →
    ∃ r f, V.mem r U ∧ V.mem f U ∧ V.Map f a r ∧ ∀ i, V.mem i a → Place V U t e i (V.app f i)

theorem replace_place (h : Universe V k χ H) (m : V.mem A H)
    (p : ∀ i, V.mem i A → ∃ y, Place V H T E i y ∧ ∀ z, Place V H T E i z → z = y) :
    ∃ r f, V.mem r H ∧ V.mem f H ∧ V.Map f A r ∧ ∀ i, V.mem i A → Place V H T E i (V.app f i) := by
  let env := push H (push T (V.env E))
  obtain ⟨φ,d⟩ := dPlace V 2 3 4 1 0
  have e (x y) : φ.holds V.mem (push y (push x env)) ↔ Place V H T E x y := d _
  obtain ⟨R,r⟩ := V.laws.replacement φ env A (by
    intro i a
    obtain ⟨y,w,n⟩ := p i a
    exact ⟨_,(e _ _).mpr w,fun _ t => n _ ((e _ _).mp t)⟩)
  have l (y) : V.mem y R ↔ ∃ i, V.mem i A ∧ Place V H T E i y :=
    (r _).trans (exists_congr fun _ => and_congr_right fun _ => e _ _)
  obtain ⟨f,b⟩ := V.relate A R env (fun s => Place V (s 2) (s 3) (s 4) (s 0) (s 1))
    (dPlace V 5 6 7 0 1)
  change V.Rel A R f (Place V H T E) at b
  obtain ⟨g,w⟩ := b.map (by
    intro i a
    obtain ⟨y,v,n⟩ := p i a
    exact ⟨_,(l _).mpr ⟨i,a,v⟩,v,fun _ _ o => n _ o⟩)
  have onto : V.Onto f A R := by
    intro y u
    obtain ⟨i,a,v⟩ := (l y).mp u
    exact ⟨_,a,map_at g ((b.2 _ _ a u).mpr v)⟩
  have inside : V.sub R H := by
    intro y u
    obtain ⟨_,_,v⟩ := (l y).mp u
    exact local_value h.transitive v
  exact ⟨_,_,closed_small h inside (ZFCModel.trans (size_of_range g onto) (small_mem h m)),
    small_map h m g (fun _ a => local_value h.transitive (w _ a)),g,w⟩

end IU13B2.Dyadic.InternalTree
