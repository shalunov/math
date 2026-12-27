import IU631Code

open IU823
open ZFSet (pair)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631
open scoped Classical
set_option maxHeartbeats 1000000
universe u v
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β} {n : ℕ}

instance (M : U) : Small.{0} (QuotM M) := small_of_surjective (q_onto M)

/-- Equipotence with an internal graph, in the direction from the ambient set onto S. -/
def Full (B : Box Z β) (S : Set β) : Prop :=
  ∃ e : β → β, V B (fun x => B.c (e x)) ∧ Function.Injective e ∧ Set.range e = S

theorem fullProd (A : Box Z α) {S : Set β} (h : Full B S) :
    Full (A.prod B) {x | x.2 ∈ S} := by
  obtain ⟨e,g,i,rfl⟩ := h
  refine ⟨fun x => (x.1,e x.2),(V.fst A B).pairing (g.comp (r:=Prod.snd)
    (V.snd A B)),fun x y k => Prod.ext (Prod.mk.inj k).1 (i (Prod.mk.inj k).2),?_⟩
  ext x
  exact ⟨by rintro ⟨y,rfl⟩; exact ⟨y.2,rfl⟩,by rintro ⟨y,h⟩; exact ⟨(x.1,y),Prod.ext rfl h⟩⟩

def edge (g a b : U) := pair a b ∈ g

/-- The entire set g, including the exclusion of any extraneous edges. -/
structure MapOn (M : U) (P : α → Prop) (a : α → U) (b : β → U) (g : U) : Prop where
  mem : g ∈ M
  total : ∀ x, P x → ∃! y, edge g (a x) (b y)
  exactDomain : ∀ t ∈ g, ∃ x y, P x ∧ pair (a x) (b y) = t

theorem MapOn.single {P : α → Prop} {a : α → U} {b : β → U} {g : U}
    (h : MapOn M P a b g) {x : α} (hx : P x) {y z : β}
    (hy : edge g (a x) (b y)) (hz : edge g (a x) (b z)) : y = z :=
  (h.total x hx).unique hy hz

theorem edgeD {f g : α → U} {s : U} (hs : s ∈ M) (hf : V A f) (hg : V A g) :
    D A (fun x => edge s (f x) (g x)) :=
  (hf.pairing hg).mem (V.const hs)

/-- Separate a partial functional graph, filling invalid inputs by one fixed value.
The code a may identify different presentations of an unordered input. -/
theorem totalize [Small.{0} α] [Small.{0} β]
    {P : α → Prop} {a : α → U} {R : α → β → Prop} (h : D A P) (ha : V A a)
    (inj : Function.Injective B.c) (d : β)
    (r : D (A.prod B) (fun x => R x.1 x.2))
    (ext : ∀ x z, P x → P z → a x = a z → ∀ y, R x y ↔ R z y)
    (uniq : ∀ x, P x → ∀ y z, R x y → R x z → y = z) :
    ∃ g, MapOn M P a B.c g ∧ ∀ x, P x → ∀ y, R x y → edge g (a x) (B.c y) := by
  let T (x : α) (y : β) := R x y ∨ (¬ (∃ z, R x z)) ∧ y = d
  have u (x : α) (hx : P x) (y z : β) (hy : T x y) (hz : T x z) : y = z := by
    rcases hy with hy|⟨hy,rfl⟩ <;> rcases hz with hz|⟨hz,rfl⟩
    · exact uniq x hx y z hy hz
    · exact (hz ⟨_,hy⟩).elim
    · exact (hy ⟨_,hz⟩).elim
    · rfl
  have v : D (A.prod B) (fun x => P x.1 ∧ T x.1 x.2) := by
    have ed := ((V.snd A B).eq (V.const (B.mem d))).congr fun _ => inj.eq_iff
    exact (h.up B).and (r.or (((D.ex (r:=R) B r).not.up B).and ed))
  let L := cut (A.prod B) v
  let f := fun x : {x : α × β // P x.1 ∧ T x.1 x.2} => pair (a x.val.1) (B.c x.val.2)
  have vf : V L f := ((ha.up B).pairing (V.snd A B)).comp (r:=Subtype.val) (down v)
  let g := ZFSet.range f
  have e (x : α) (hx : P x) (y : β) : edge g (a x) (B.c y) ↔ T x y := by
    rw [edge,ZFSet.mem_range]
    constructor
    · rintro ⟨⟨⟨z,w⟩,hz,hw⟩,he⟩
      change pair (a z) (B.c w) = _ at he
      obtain ⟨k,l⟩ := ZFSet.pair_injective he
      have ew := inj l
      subst w
      unfold T at *
      simp only [← ext z x hz hx k]
      exact hw
    · exact fun t => ⟨⟨(x,y),hx,t⟩,rfl⟩
  refine ⟨g,⟨vf.image,?_,?_⟩,fun x hx y hy => (e x hx y).mpr (.inl hy)⟩
  · intro x hx
    have ex : ∃ y, T x y := by
      by_cases hr : ∃ y, R x y
      · obtain ⟨y,hy⟩ := hr
        exact ⟨y,.inl hy⟩
      · exact ⟨d,.inr ⟨hr,rfl⟩⟩
    obtain ⟨y,hy⟩ := ex
    exact ⟨y,(e x hx y).mpr hy,fun z hz => u x hx z y ((e x hx z).mp hz) hy⟩
  · intro t ht
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp ht
    exact ⟨_,_,x.property.1,rfl⟩

def bag (B : Box Z β) (x : Fin n → β) := ZFSet.range fun i => B.c (x i)

theorem bagV (B : Box Z β) (n : ℕ) : V (vec B n) (bag B) :=
  finiteRange B (g:=fun (x : Fin n → β) i => x i) (entry B)

theorem sameBag (hi : Function.Injective B.c) {x y : Fin n → β} (e : bag B x = bag B y) :
    ∀ i, ∃ j, x i = y j := by
  intro i
  have h : B.c (x i) ∈ bag B y := e ▸ (show B.c (x i) ∈ bag B x from ZFSet.mem_range.mpr ⟨i,rfl⟩)
  obtain ⟨j,hj⟩ := ZFSet.mem_range.mp h
  exact ⟨j,(hi hj).symm⟩

def Witness (B : Box Z β) (n : ℕ) (a : (Fin n → β) → U) (g : U) :=
  MapOn M Function.Injective a B.c g ∧
  ∀ S, Full B S → ∀ y, ∃ x, Function.Injective x ∧ (∀ i, x i ∈ S) ∧ edge g (a x) (B.c y)

abbrev Tag (κ : Ordinal.{0}) := Set.Iio κ
variable {κ : Ordinal.{0}}

def K (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) : Box Z (Tag κ) :=
  ⟨fun a => a.val.toZFSet,κ.toZFSet,h,fun _ => Ordinal.mem_toZFSet_iff.trans
    ⟨fun ⟨a,ha,e⟩ => ⟨⟨a,ha⟩,e⟩,fun ⟨x,e⟩ => ⟨_,x.property,e⟩⟩⟩

theorem ki (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) : Function.Injective (K Z h).c :=
  fun _ _ e => Subtype.ext (Ordinal.toZFSet_injective e)

abbrev X (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) := (Q Z).prod (K Z h)
theorem qi (Z : TransitiveZF M) : Function.Injective (Q Z).c := Subtype.val_injective

theorem xi (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) : Function.Injective (X Z h).c := by
  intro x y e
  obtain ⟨a,b⟩ := ZFSet.pair_injective e
  exact Prod.ext (qi Z a) (ki Z h b)

def Good (b : Tag κ → ℕ) (s : Fin n → Tag κ) (i : Fin 3 → Fin n) : Prop :=
  Function.Injective i ∧ ∀ j, b (s (i j)) = b (s (i 0))

def H (b : Tag κ → ℕ) (s : Fin n → Tag κ) := StrictMono s ∧ ∃ i, Good b s i

def TestCode (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) (a : RealM M × (Fin n → Tag κ)) :=
  pair ((C Z).c a.1) (bag (K Z h) a.2)

def Criterion (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) (n : ℕ) (b : Tag κ → ℕ) (f : U) :=
  MapOn M (fun a : RealM M × (Fin n → Tag κ) => H b a.2) (TestCode Z h) (K Z h).c f ∧
  ∀ S, Full (K Z h) S → ∀ y, ∃ x, ∃ (s : Fin n → Tag κ), H b s ∧ (∀ i, s i ∈ S) ∧
    edge f (TestCode Z h (x,s)) ((K Z h).c y)

end IU631
