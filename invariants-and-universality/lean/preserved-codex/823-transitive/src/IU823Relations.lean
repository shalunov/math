import IU823Sets
open ZFSet (pair)
open IU1082 (nat)
noncomputable section
namespace IU823
universe u v w
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β}
variable {n m : α → ℕ}

set_option maxHeartbeats 1200000
def rel (p : ℕ → ℕ → Prop) : U :=
  ZFSet.range fun z : {z : ℕ × ℕ // p z.1 z.2} => pair (nat z.val.1) (nat z.val.2)
theorem rel_sub (p : ℕ → ℕ → Prop) : rel p ⊆ ZFSet.prod om om := by
  intro t ht
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ht
  exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_range.mpr ⟨_,rfl⟩,ZFSet.mem_range.mpr ⟨_,rfl⟩⟩

theorem at_rel {p : ℕ → ℕ → Prop} {i j : ℕ} : At (rel p) i j ↔ p i j := by
  constructor
  · intro h
    obtain ⟨⟨⟨u,v⟩,e⟩,h'⟩ := ZFSet.mem_range.mp h
    obtain ⟨a,b⟩ := ZFSet.pair_injective h'
    obtain rfl := IU1082.nat_injective a
    obtain rfl := IU1082.nat_injective b
    exact e
  · exact fun h => ZFSet.mem_range.mpr ⟨⟨(i,j),h⟩,rfl⟩

theorem V.rel {p : α → ℕ → ℕ → Prop}
    (h : D ((A.prod (N Z)).prod (N Z)) (fun x => p x.1.1 x.1.2 x.2)) :
    V A (fun a => IU823.rel (p a)) := by
  apply V.subset (grid Z) (fun _ => rel_sub _)
  let G := A.prod (grid Z)
  have u := V.fst A (grid Z)
  have v := (V.fst (N Z) (N Z)).comp (B:=G) (r:=Prod.snd) (V.snd _ _)
  have w := (V.snd (N Z) (N Z)).comp (B:=G) (r:=Prod.snd) (V.snd _ _)
  exact (h.comp (B:=G) (r:=fun x => ((x.1,x.2.1),x.2.2))
      ((u.pairing v).pairing w)).congr fun x => at_rel.symm

def Seed (s : U) (x n : ℕ) : Prop := At s x n
def Branch (f g : U) (x : ℕ) : ℕ → ℕ → Prop
  | 0 => fun y => At f x y
  | n+1 => fun y => ∃ t, Branch f g x n t ∧ At g (Nat.pair x (Nat.pair n t)) y

def sectionSet (p : ℕ → Prop) : U := ZFSet.range fun x : {n // p n} => nat x.val

theorem section_sub (p : ℕ → Prop) : sectionSet p ⊆ om := by
  intro x h
  obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp h
  exact ZFSet.mem_range.mpr ⟨y.val,rfl⟩

theorem mem_section {p : ℕ → Prop} {x : ℕ} : nat x ∈ sectionSet p ↔ p x := by
  constructor
  · intro h
    obtain ⟨⟨y,h⟩,e⟩ := ZFSet.mem_range.mp h
    exact IU1082.nat_injective e ▸ h
  · exact fun h => ZFSet.mem_range.mpr ⟨⟨x,h⟩,rfl⟩

theorem V.sectionSet {p : α → ℕ → Prop}
    (h : D (A.prod (N Z)) (fun x => p x.1 x.2)) :
    V A (fun x => IU823.sectionSet (p x)) :=
  V.subset (N Z) (fun _ => section_sub _) (h.congr fun _ => mem_section.symm)

abbrev Bits (M : U) := Sub M om
abbrev bits (Z : TransitiveZF M) := (N Z).sub
def advance (g : U) (x i : ℕ) (u : U) (y : ℕ) :=
  ∃ t : ℕ, nat t ∈ u ∧ At g (Nat.pair x (Nat.pair i t)) y

theorem V.advance {g u : α → U} (hg : V A g) (hx : Num A n) (hi : Num A m)
    (hu : V A u) : V A (fun a => IU823.sectionSet (IU823.advance (g a) (n a) (m a) (u a))) := by
  apply V.sectionSet
  apply D.ex (N Z)
  have t := Num.last (A.prod (N Z))
  exact (t.v.mem ((hu.up _).up _)).and (((hg.up _).up _).atN
    (((hx.up _).up _).pair (((hi.up _).up _).pair t)) ((Num.last A).up _))

def bump (Z : TransitiveZF M) (g : U) (hg : g ∈ M) (x i : ℕ) (u : Bits M) : Bits M :=
  ⟨sectionSet (advance g x i u.val),
    ((V.const (A:=N Z) hg).advance (Num.const x) (Num.const i)
      (V.const u.property.1)).memM 0, section_sub _⟩

def start (Z : TransitiveZF M) (f : U) (hf : f ∈ M) (x : ℕ) : Bits M :=
  ⟨sectionSet (At f x),
    (V.sectionSet (p:=fun _ => At f x) (A:=N Z)
      ((V.const hf).atN (Num.const x) (Num.last _))).memM 0,section_sub _⟩

theorem branch_eq (Z : TransitiveZF M) {f g : U} (hf : f ∈ M) (hg : g ∈ M) (x i y : ℕ) :
    nat y ∈ (Nat.rec (motive:=fun _ => Bits M) (start Z f hf x) (bump Z g hg x) i).val ↔
    Branch f g x i y := by
  induction i generalizing y with
  | zero => exact mem_section
  | succ i ih =>
    rw [Branch]
    change nat y ∈ sectionSet (advance _ _ _ _) ↔ _
    rw [mem_section]
    exact exists_congr fun t => and_congr (ih t) Iff.rfl

theorem D.branch {f g : α → U} {k : α → ℕ} (hf : V A f) (hg : V A g)
    (hx : Num A n) (hi : Num A m) (hy : Num A k) :
    D A (fun a => Branch (f a) (g a) (n a) (m a) (k a)) := by
  let b := fun a => start Z (f a) (hf.memM a) (n a)
  let s := fun a => bump Z (g a) (hg.memM a) (n a)
  have hb : V A (fun a => (bits Z).c (b a)) :=
    V.sectionSet (p:=fun a => At (f a) (n a))
      ((hf.up _).atN (hx.up _) (Num.last A))
  have hs : V ((A.prod (N Z)).prod (bits Z))
      (fun p => (bits Z).c (s p.1.1 p.1.2 p.2)) :=
    ((hg.up _).up _).advance ((hx.up _).up _) ((Num.last A).up _) (V.snd _ _)
  have hi' := V.iter (b:=b) (s:=s) (bits Z) (fun _ _ e => Subtype.ext e) hi hb hs
  exact (hy.v.mem hi').congr fun a => branch_eq Z (hf.memM a) (hg.memM a) _ _ _

def stepPair (f g : U) (i j : ℕ) : Prop := ∃ u v, At f i u ∧ At g i v ∧ Nat.pair u v = j
def stepComp (f g : U) (i j : ℕ) : Prop := ∃ u, At g i u ∧ At f u j
def stepPrim (f g : U) (i j : ℕ) : Prop := Branch f g i.unpair.1 i.unpair.2 j
def stepMu (f : U) (i j : ℕ) : Prop := At f (Nat.pair i j) 0 ∧
  ∀ t < j, ∃ d : ℕ, 0 < d ∧ At f (Nat.pair i t) d

variable {f g : α → U}
theorem D.stepPair (hf : V A f) (hg : V A g) (hi : Num A n) (hj : Num A m) :
    D A (fun a => IU823.stepPair (f a) (g a) (n a) (m a)) := by
  unfold IU823.stepPair
  apply D.ex (N Z)
  apply D.ex (N Z)
  have i := (hi.up (N Z)).up (N Z)
  have u := (Num.last A).up (N Z)
  have v := Num.last (A.prod (N Z))
  exact (((hf.up _).up _).atN i u).and ((((hg.up _).up _).atN i v).and
    ((u.pair v).eq ((hj.up _).up _)))

theorem D.stepComp (hf : V A f) (hg : V A g) (hi : Num A n) (hj : Num A m) :
    D A (fun a => IU823.stepComp (f a) (g a) (n a) (m a)) := by
  unfold IU823.stepComp
  apply D.ex (N Z)
  exact ((hg.up _).atN (hi.up _) (Num.last A)).and ((hf.up _).atN (Num.last A) (hj.up _))

theorem D.stepPrim (hf : V A f) (hg : V A g) (hi : Num A n) (hj : Num A m) :
    D A (fun a => IU823.stepPrim (f a) (g a) (n a) (m a)) :=
  D.branch hf hg hi.left hi.right hj

theorem D.stepMu (hf : V A f) (hi : Num A n) (hj : Num A m) :
    D A (fun a => IU823.stepMu (f a) (n a) (m a)) := by
  unfold IU823.stepMu
  apply D.and (hf.atN (hi.pair hj) (Num.const 0))
  apply D.all (N Z)
  apply D.imp ((Num.last A).lt (hj.up _))
  apply D.ex (N Z)
  have d := Num.last (A.prod (N Z))
  exact ((Num.const 0).lt d).and (((hf.up _).up _).atN
    (((hi.up _).up _).pair ((Num.last A).up _)) d)
end IU823
