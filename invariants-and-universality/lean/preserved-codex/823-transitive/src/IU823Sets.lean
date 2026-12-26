import IU823Iter
open ZFSet (pair)
open IU1082 (nat)
noncomputable section
namespace IU823
universe u v w
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β}
variable {n m : α → ℕ}

set_option maxHeartbeats 800000

theorem D.restrict {p : α → Prop} (hp : D A p) :
    ∃ s ∈ M, ∀ t, t ∈ s ↔ ∃ x : {a // p a}, A.c x.val = t := by
  obtain ⟨s,hs,h⟩ := hp.set
  refine ⟨s,hs,fun t => (h t).trans ?_⟩
  exact ⟨fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩,fun ⟨x,e⟩ => ⟨x.val,x.property,e⟩⟩

theorem Box.of_equiv {e : β → U} {p : α → Prop} (h : D A p)
    (he : ∀ t, (∃ x, p x ∧ A.c x = t) ↔ ∃ y, e y = t) :
    ∃ b ∈ M, ∀ t, t ∈ b ↔ ∃ y, e y = t := by
  obtain ⟨s,hs,h⟩ := h.set
  exact ⟨s,hs,fun t => (h t).trans (he t)⟩

def Box.make (Z : TransitiveZF M) (e : α → U)
    (h : ∃ b ∈ M, ∀ t, t ∈ b ↔ ∃ y, e y = t) : Box Z α :=
  ⟨e,h.choose,h.choose_spec.1,h.choose_spec.2⟩

theorem Box.pow_mem (B : Box Z β) {s : U} :
    s ∈ B.sub.set ↔ s ∈ M ∧ s ⊆ B.set := by
  rw [B.sub.spec]
  exact ⟨by rintro ⟨⟨y,h⟩,rfl⟩; exact h,fun h => ⟨⟨s,h⟩,rfl⟩⟩

theorem V.by_graph {f : α → U} (B : Box Z β) (hf : ∀ a, f a ∈ B.set)
    (hp : D (A.prod B) (fun p => B.c p.2 = f p.1)) : V A f := by
  choose r hr using fun a => (B.spec _).mp (hf a)
  have h := V.of_def (A:=A) (r:=r) B (hp.congr (by intro x; rw [hr]))
  exact h.congr hr

theorem TransitiveZF.empty (Z : TransitiveZF M) : (∅ : U) ∈ M := by
  simpa [IU1082.nat] using Z.natural 0

theorem TransitiveZF.insert {x s : U} (Z : TransitiveZF M) (hx : x ∈ M) (hs : s ∈ M) :
    insert x s ∈ M := by
  have e : Insert.insert x s = ({x} : U) ∪ s := by
    ext u
    simp [ZFSet.mem_insert_iff,ZFSet.mem_union]
  rw [e]
  exact Z.basic.union (Z.basic.singleton hx) hs

theorem V.image {f : α → U} (hf : V A f) [Small.{0} α] :
    ZFSet.range f ∈ M := by
  have hm := hf.memM
  obtain ⟨s,hs,e⟩ := hf
  obtain ⟨b,hb,he⟩ := Z.replacement A.set A.ok [s] (by simp [hs])
    (.mem (.pair (.var 1) (.var 0)) (.var 2)) (by rfl) (by
    intro x hx
    obtain ⟨a,rfl⟩ := (A.spec _).mp hx
    have hh (y : U) (hy : y ∈ M) :
        IUActualGroundForcing.Membership.Formula.Realize M [y,A.c a,s]
          (.mem (.pair (.var 1) (.var 0)) (.var 2)) ↔ y = f a :=
      (Z.truth (by simp [hy,A.mem,hs]) (by rfl)).trans (e a y)
    exact ⟨_,⟨hm a,(hh _ (hm a)).mpr rfl⟩,fun y h => (hh y h.1).mp h.2⟩)
  suffices b = ZFSet.range f by rwa [← this]
  apply ZFSet.ext
  intro y
  rw [he,ZFSet.mem_range]
  have hh (a : α) (hy : y ∈ M) :
      IUActualGroundForcing.Membership.Formula.Realize M [y,A.c a,s]
        (.mem (.pair (.var 1) (.var 0)) (.var 2)) ↔ y = f a :=
    (Z.truth (by simp [hy,A.mem,hs]) (by rfl)).trans (e a y)
  constructor
  · rintro ⟨hy,x,hx,h⟩
    obtain ⟨a,rfl⟩ := (A.spec _).mp hx
    exact ⟨a,((hh _ hy).mp h).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨hm _,_,(A.spec _).mpr ⟨a,rfl⟩,(hh a (hm _)).mpr rfl⟩

def bit (x : ℕ → Bool) (i : ℕ) := (x i).toNat

theorem V.bit {x : α → ℕ → Bool} (h : V A (fun a => IU1082.real (x a))) (i : Num A n) :
    Num A (fun a => IU823.bit (x a) (n a)) := by
  classical
  apply (Num.ite (i.v.mem h) (Num.const 1) (Num.const 0)).congr
  intro a
  rw [IU1082.mem_real]
  simp [IU823.bit,Bool.toNat]

theorem real_sub (x : ℕ → Bool) : IU1082.real x ⊆ om := by
  intro t ht
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ht
  exact ZFSet.mem_range.mpr ⟨i.val,rfl⟩

abbrev RealM (M : U) := {x : ℕ → Bool // IU1082.real x ∈ M}

def Box.real (Z : TransitiveZF M) : Box Z (RealM M) :=
  Box.make Z (fun x : RealM M => IU1082.real x.val) (by
    refine ⟨(N Z).sub.set,(N Z).sub.ok,fun t => ?_⟩
    rw [Box.pow_mem]
    constructor
    · rintro ⟨ht,hs⟩
      classical
      let x (n : ℕ) := decide (IU1082.nat n ∈ t)
      have e : IU1082.real x = t := by
        apply ZFSet.ext
        intro u
        by_cases h : u ∈ om
        · obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
          rw [IU1082.mem_real]
          exact decide_eq_true_iff
        · exact iff_of_false (fun h' => h (real_sub x h')) (fun h' => h (hs h'))
      exact ⟨⟨x,by rwa [e]⟩,e⟩
    · rintro ⟨x,rfl⟩; exact ⟨x.property,real_sub _⟩)

theorem V.real {x : α → ℕ → Bool}
    (h : D (A.prod (N Z)) (fun p => x p.1 p.2 = true)) :
    V A (fun a => IU1082.real (x a)) :=
  V.subset (N Z) (fun _ => real_sub _) (h.congr fun _ => (IU1082.mem_real _ _).symm)

abbrev grid (Z : TransitiveZF M) := (N Z).prod (N Z)
abbrev Bank (M : U) := Sub M (ZFSet.prod om om)
abbrev bank (Z : TransitiveZF M) := (grid Z).sub

def At (s : U) (i j : ℕ) : Prop := pair (nat i) (nat j) ∈ s

theorem V.atN {s : α → U} (h : V A s) (i : Num A n) (j : Num A m) :
    D A (fun a => At (s a) (n a) (m a)) := (i.v.pairing j.v).mem h

theorem seq_sub (p : ℕ → ℕ) : seqCode p ⊆ ZFSet.prod om om := by
  intro t ht
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ht
  exact ZFSet.mem_prod.mpr ⟨_,ZFSet.mem_range.mpr ⟨i,rfl⟩,_,
    ZFSet.mem_range.mpr ⟨p i,rfl⟩,rfl⟩

theorem at_seq {p : ℕ → ℕ} {i j : ℕ} : At (seqCode p) i j ↔ p i = j :=
  (IU1082.mem_graph _ _ _).trans IU1082.nat_injective.eq_iff

theorem V.read {x : α → ℕ → ℕ} (h : V A (fun a => seqCode (x a))) (i : Num A n) :
    Num A (fun a => x a (n a)) :=
  Num.of_def (((h.up _).atN (i.up _) (Num.last A)).congr fun _ => at_seq.trans eq_comm)

theorem V.seq {x : α → ℕ → ℕ} (h : Num (A.prod (N Z)) (fun p => x p.1 p.2)) :
    V A (fun a => seqCode (x a)) := by
  apply V.subset (grid Z) (fun _ => seq_sub _)
  have v := h.comp (B:=A.prod (grid Z)) (f:=fun x => (x.1,x.2.1))
    ((V.fst A _).pairing ((V.fst (N Z) (N Z)).comp (r:=Prod.snd) (V.snd A (grid Z))))
  have k : Num (A.prod (grid Z)) (fun x => x.2.2) :=
    (Num.last (N Z)).comp (f:=Prod.snd) (V.snd _ _)
  exact (v.eq k).congr fun _ => at_seq.symm

end IU823
