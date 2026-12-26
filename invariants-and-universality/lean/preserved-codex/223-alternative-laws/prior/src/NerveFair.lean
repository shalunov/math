import NerveModel

/-! Fair full events have a null Borel exception with a code in M.
A countable external list of exceptions is never presumed to have a code in M. -/

open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
noncomputable section
namespace IU223
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {M : U} {Z : TransitiveZF M} {α : Type*} {I J : Type} {A : Box Z α}
open IU1082 (Code)
open MeasureTheory

theorem condVal {p : α → Prop} [DecidablePred p] {f g : α → U}
    (hp : D A p) (hf : V A f) (hg : V A g) :
    V A (fun a => if p a then f a else g a) := by
  obtain ⟨b,hb,h⟩ := hp
  obtain ⟨s,hs,e⟩ := hf
  obtain ⟨t,ht,d⟩ := hg
  apply V.build (fun x => by
    split
    · exact V.memM (A:=A) (f:=f) ⟨s,hs,e⟩ x
    · exact V.memM (A:=A) (f:=g) ⟨t,ht,d⟩ x)
    [b,s,t] (by simp [hb,hs,ht])
    (.ex (.conj (.eq (.var 1) (.pair (.var 2) (.var 0)))
      (.disj (.conj (.mem (.var 2) (.var 3)) (.mem (.var 1) (.var 4)))
        (.conj (.neg (.mem (.var 2) (.var 3))) (.mem (.var 1) (.var 5)))))) (by rfl)
  intro a y _
  change (∃ z ∈ M, y = pair (A.c a) z ∧
    (A.c a ∈ b ∧ y ∈ s ∨ A.c a ∉ b ∧ y ∈ t)) ↔ _
  rw [h]
  constructor
  · rintro ⟨z,_,rfl,(⟨u,v⟩|⟨u,v⟩)⟩
    · rw [ite_eq_left u,(e _ _).mp v]
    · rw [ite_eq_right u,(d _ _).mp v]
  · rintro rfl
    split
    · exact ⟨_,V.memM (A:=A) (f:=f) ⟨s,hs,e⟩ a,rfl,.inl ⟨by assumption,(e _ _).mpr rfl⟩⟩
    · exact ⟨_,V.memM (A:=A) (f:=g) ⟨t,ht,d⟩ a,rfl,.inr ⟨by assumption,(d _ _).mpr rfl⟩⟩

theorem code_union {s : ℕ → Code} (h : V (N Z) (fun i => (s i).raw)) :
    (Code.join s).raw ∈ M :=
  Z.basic.pair (Z.natural 1) ((V.self (N Z)).pairing h).image

theorem code_neg {c : Code} (Z : TransitiveZF M) (h : c.raw ∈ M) :
    c.neg.raw ∈ M := Z.basic.pair (Z.natural 0) h

def bothCodes (c d : Code) := Code.join (fun i => if i=0 then c else d)

theorem both_inside (Z : TransitiveZF M) {c d : Code}
    (hc : c.raw ∈ M) (hd : d.raw ∈ M) : (bothCodes c d).raw ∈ M := by
  apply code_union (Z:=Z)
  have hi : Num (N Z) id := V.self (N Z)
  apply (condVal (hi.eq (Num.const 0)) (V.const hc) (V.const hd)).congr
  intro n
  simp only [id_eq]
  split <;> rfl

theorem both_denote (c d : Code) : (bothCodes c d).denote = c.denote ∪ d.denote := by
  ext x
  simp only [bothCodes,Code.denote,Set.mem_iUnion,Set.mem_union]
  constructor
  · rintro ⟨i,h⟩
    split at h <;> tauto
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

/-- Internal fair probability one. -/
def Full (p : R M → Prop) : Prop :=
  ∃ c : Code, c.raw ∈ M ∧ fairHaar c.denote = 0 ∧ ∀ x : R M, x.val ∉ c.denote → p x

/-- Positive fair probability, equivalently failure to admit a coded null cover. -/
def Positive (p : R M → Prop) := ¬ Full (fun x => ¬ p x)

variable {p q : R M → Prop}

theorem Full.mono (h : Full p) (i : ∀ x, p x → q x) : Full q := by
  obtain ⟨c,hc,n,e⟩ := h
  exact ⟨c,hc,n,fun x hx => i x (e x hx)⟩

theorem Full.both (Z : TransitiveZF M) (h : Full p) (k : Full q) : Full (fun x => p x ∧ q x) := by
  obtain ⟨c,hc,n,e⟩ := h
  obtain ⟨d,hd,m,f⟩ := k
  -- The transitive model is needed to combine the two exceptional codes.
  exact ⟨bothCodes c d,both_inside Z hc hd,by rw [both_denote,measure_union_null n m],
    fun x hx => by rw [both_denote] at hx; exact ⟨e x (fun u => hx (.inl u)),f x (fun u => hx (.inr u))⟩⟩

theorem full_of_all (Z : TransitiveZF M) (h : ∀ x, p x) : Full p := by
  have a : (Code.bit 0).raw ∈ M := Z.natural 0
  have c : Code.empty.raw ∈ M :=
    code_neg Z (both_inside Z (code_neg Z a) (code_neg Z (code_neg Z a)))
  exact ⟨Code.empty,c,by rw [Code.denote_empty,measure_empty],fun x _ => h x⟩

theorem full_finite (Z : TransitiveZF M) {β : Type} (s : Finset β) {f : β → R M → Prop}
    (h : ∀ i ∈ s, Full (f i)) : Full (fun x => ∀ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact full_of_all Z (by simp)
  | @insert i s _ ih =>
    have e := (h i (Finset.mem_insert_self _ _)).both Z (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact e.mono (by simp)

def splice (s : Finset ℕ) (x y : Tape) : Tape :=
  fun n => if n.unpair.1 ∈ s then x n else y n

theorem num_mem {n : α → ℕ} (hn : Num A n) (s : Finset ℕ) :
    D A (fun a => n a ∈ s) := by
  induction s using Finset.induction_on with
  | empty => exact (hn.eq hn).not.congr (by simp)
  | insert b s _ ih => exact ((hn.eq (Num.const b)).or ih).congr (by simp)

theorem vsplice {x y : α → Tape} (s : Finset ℕ)
    (hx : V A (fun a => real (x a))) (hy : V A (fun a => real (y a))) :
    V A (fun a => real (splice s (x a) (y a))) := by
  apply V.real
  have n := Num.last A
  have d := num_mem n.left s
  apply ((d.and (n.v.mem (hx.up _))).or (d.not.and (n.v.mem (hy.up _)))).congr
  rintro ⟨a,i⟩
  change (i.unpair.1 ∈ s ∧ nat i ∈ real (x a) ∨ i.unpair.1 ∉ s ∧ nat i ∈ real (y a)) ↔ _
  simp only [IU1082.mem_real,splice]
  split <;> tauto

def mix (Z : TransitiveZF M) (s : Finset ℕ) (x y : R M) : R M :=
  ⟨splice s x.val y.val,(vsplice (A:=N Z) (x:=fun _ => x.val) (y:=fun _ => y.val)
    s (V.const x.property) (V.const y.property)).memM 0⟩

theorem vmix {x y : α → R M} (s : Finset ℕ)
    (hx : V A (fun a => real (x a).val)) (hy : V A (fun a => real (y a).val)) :
    V A (fun a => real (mix Z s (x a) (y a)).val) :=
  vsplice (x:=fun a => (x a).val) (y:=fun a => (y a).val) s hx hy

theorem mix_row {i : ℕ} {s : Finset ℕ} (hi : i ∈ s) (x y : R M) :
    row Z i (mix Z s x y) = row Z i x := by
  apply Subtype.ext
  funext k
  simp [row,rowTape,mix,splice,hi]

theorem mix_nested (s t : Finset ℕ) (x y z : R M) :
    mix Z s (mix Z t x y) z = mix Z (s ∩ t) x (mix Z s y z) := by
  apply Subtype.ext
  funext i
  change splice s (splice t x.val y.val) z.val i = splice (s ∩ t) x.val (splice s y.val z.val) i
  by_cases h : i.unpair.1 ∈ s <;> simp [splice,h]

theorem mix_same (s t : Finset ℕ) (ht : s ⊆ t) (x y z : R M) :
    mix Z s (mix Z t x y) z = mix Z s x z := by
  apply Subtype.ext
  funext i
  change splice s (splice t x.val y.val) z.val i = splice s x.val z.val i
  by_cases h : i.unpair.1 ∈ s
  · simp [splice,h,ht h]
  · simp [splice,h]

end IU223
