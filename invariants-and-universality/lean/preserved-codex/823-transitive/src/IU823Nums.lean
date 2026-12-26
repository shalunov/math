import IU823Logic
open ZFSet (pair)
open IU1082 (nat)
noncomputable section
namespace IU823
universe u v
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β}
abbrev N (Z : TransitiveZF M) := Box.nat Z
def Num (A : Box Z α) (n : α → ℕ) := V A (fun x => nat (n x))
variable {n m : α → ℕ}
theorem Num.v (hn : Num A n) : V A (fun x => nat (n x)) := hn
theorem Num.const (i : ℕ) : Num A (fun _ => i) := V.const (Z.natural i)
theorem Num.up (hn : Num A n) (B : Box Z β) :
    Num (A.prod B) (fun x => n x.1) := hn.v.up B
theorem Num.last (A : Box Z α) : Num (A.prod (N Z)) Prod.snd := V.snd _ _
theorem Num.comp {f : β → α} (hn : Num A n) (h : V B (fun x => A.c (f x))) :
    Num B (fun x => n (f x)) := hn.v.comp (r:=f) h
theorem Num.eq (hn : Num A n) (hm : Num A m) : D A (fun x => n x = m x) :=
  (hn.v.eq hm.v).congr fun _ => IU1082.nat_injective.eq_iff
theorem nat_mem {n m : ℕ} : nat n ∈ nat m ↔ n < m := by
  simp [nat,Ordinal.toZFSet_mem_toZFSet_iff]
theorem Num.lt (hn : Num A n) (hm : Num A m) : D A (fun x => n x < m x) :=
  (hn.v.mem hm.v).congr fun _ => nat_mem
theorem Num.le (hn : Num A n) (hm : Num A m) : D A (fun x => n x ≤ m x) :=
  (hm.lt hn).not.congr fun _ => not_lt
theorem Num.of_def (h : D (A.prod (N Z)) (fun x => x.2 = n x.1)) : Num A n :=
  V.of_def (r:=n) (N Z) (h.congr fun _ => IU1082.nat_injective.eq_iff.symm)

theorem Num.succ (hn : Num A n) : Num A (fun a => n a + 1) := by
  apply Num.of_def
  let G := A.prod (N Z)
  have h := (hn.up (N Z)).lt (Num.last A)
  have j := ((hn.up (N Z)).up (N Z)).lt (Num.last G)
  have k := (Num.last G).lt ((Num.last A).up (N Z))
  have z := D.ex (A:=G) (r:=fun p i => n p.1 < i ∧ i < p.2) (N Z) (j.and k)
  apply (h.and z.not).congr
  rintro ⟨a,b⟩
  change (n a < b ∧ ¬∃ i, n a < i ∧ i < b) ↔ b = n a + 1
  constructor
  · rintro ⟨l,r⟩
    by_contra ne
    exact r ⟨n a + 1,by omega,by omega⟩
  · rintro rfl
    exact ⟨by omega,by rintro ⟨i,h1,h2⟩; omega⟩

abbrev Sub (M s : U) := {t : U // t ∈ M ∧ t ⊆ s}
def Box.sub (A : Box Z α) : Box Z (Sub M A.set) where
  c x := x.val
  set := (Z.base.power _ A.ok).choose
  ok := (Z.base.power _ A.ok).choose_spec.1
  spec := by
    intro t
    have h := (Z.base.power _ A.ok).choose_spec
    constructor
    · intro ht
      have tm := Z.transitive ht h.1
      exact ⟨⟨t,tm,fun _ hu => (h.2 _ tm).mp ht _ (Z.transitive hu tm) hu⟩,rfl⟩
    · rintro ⟨⟨t,hm,hs⟩,rfl⟩
      exact (h.2 _ hm).mpr fun _ _ hu => hs hu

theorem V.subset {f : α → U} (B : Box Z β) (hf : ∀ a, f a ⊆ B.set)
    (hp : D (A.prod B) (fun p => B.c p.2 ∈ f p.1)) : V A f := by
  have hm (a : α) : f a ∈ M := by
    have hv := hp.comp (B:=B) (r:=fun x => (a,x)) ((V.const (A.mem a)).pairing (V.self B))
    obtain ⟨t,ht,e⟩ := hv.set
    suffices f a = t by rwa [this]
    apply ZFSet.ext
    intro z
    rw [e]
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := (B.spec _).mp (hf a h)
      exact ⟨x,h,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact h
  let r : α → Sub M B.set := fun a => ⟨_,hm a,hf a⟩
  apply V.of_def (r:=r) B.sub
  let G := A.prod B.sub
  have t := (V.snd G B).mem ((V.snd A B.sub).up B)
  have u := hp.comp (B:=G.prod B) (r:=fun x => (x.1.1,x.2))
    (((V.fst A B.sub).up B).pairing (V.snd G B))
  apply (D.all (A:=G) (r:=fun x b => B.c b ∈ x.2.val ↔ B.c b ∈ f x.1)
    B (t.iff u)).congr
  rintro ⟨a,b⟩
  change (∀ y, B.c y ∈ b.val ↔ B.c y ∈ f a) ↔ b.val = f a
  constructor
  · intro h
    exact ZFSet.ext fun z => by
      by_cases hz : z ∈ B.set
      · obtain ⟨y,rfl⟩ := (B.spec _).mp hz
        exact h y
      · exact iff_of_false (fun h => hz (b.property.2 h)) (fun h => hz (hf _ h))
  · intro h y; rw [h]

theorem TransitiveZF.fin {M : U} (Z : TransitiveZF M)
    (n : ℕ) (f : ℕ → U) (hm : ∀ i, f i ∈ M) :
    ∃ t ∈ M, ∀ u, u ∈ t ↔ ∃ i < n, f i = u := by
  induction n with
  | zero =>
    have m : (∅ : U) ∈ M := by simpa [nat] using Z.natural 0
    exact ⟨_,m,by simp⟩
  | succ i ih =>
    obtain ⟨s,ms,e⟩ := ih
    refine ⟨_,Z.basic.union ms (Z.basic.singleton (hm i)),fun z => ?_⟩
    rw [ZFSet.mem_union,e,ZFSet.mem_singleton]
    constructor
    · rintro (⟨j,hj,rfl⟩|rfl)
      · exact ⟨j,by omega,rfl⟩
      · exact ⟨i,by omega,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact .inl ⟨j,lt,rfl⟩
      · exact .inr rfl

theorem trace_iff (B : Box Z β) (inj : Function.Injective B.c)
    (b : β) (s : ℕ → β → β) (n : ℕ) (z : β) :
    (∃ g : Sub M ((N Z).prod B).set,
      pair (nat 0) (B.c b) ∈ g.val ∧
      (∀ i : ℕ, i < n → ∀ y : β, pair (nat i) (B.c y) ∈ g.val →
        pair (nat (i+1)) (B.c (s i y)) ∈ g.val) ∧
      ∀ y : β, pair (nat n) (B.c y) ∈ g.val → B.c y = B.c z) ↔
    B.c z = B.c (Nat.rec (motive:=fun _ => β) b s n) := by
  let t (i : ℕ) := Nat.rec (motive:=fun _ => β) b s i
  constructor
  · rintro ⟨g,h0,hs,he⟩
    have h (i : ℕ) (hi : i ≤ n) : pair (nat i) (B.c (t i)) ∈ g.val := by
      induction i with
      | zero => exact h0
      | succ i ih => exact hs i hi _ (ih (by omega))
    exact (he _ (h n le_rfl)).symm
  · intro e
    obtain ⟨u,hu,he⟩ := Z.fin (n+1) (fun i => pair (nat i) (B.c (t i)))
      (fun i => Z.basic.pair (Z.natural i) (B.mem _))
    have sub : u ⊆ ((N Z).prod B).set := by
      intro w hw
      obtain ⟨i,_,rfl⟩ := (he w).mp hw
      exact (((N Z).prod B).spec _).mpr ⟨(i,t i),rfl⟩
    have uniq {i : ℕ} {y : β} (h : pair (nat i) (B.c y) ∈ u) : t i = y := by
      obtain ⟨j,_,ej⟩ := (he _).mp h
      obtain ⟨h₁,h₂⟩ := ZFSet.pair_injective ej
      obtain rfl := IU1082.nat_injective h₁
      exact inj h₂
    refine ⟨⟨u,hu,sub⟩,(he _).mpr ⟨0,by omega,rfl⟩,?_,?_⟩
    · intro i hi y hy
      obtain rfl := uniq hy
      exact (he _).mpr ⟨i+1,by omega,rfl⟩
    · intro y hy
      obtain rfl := uniq hy
      exact e.symm
end IU823
