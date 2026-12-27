import IU13BMachine

/-! Separation and Replacement for scoped pure membership formulas.
The environment of a replacement instance starts with the input and
the output, followed by the fixed parameters. No parameters are tables. -/
noncomputable section
namespace IU13B.Arith
open IUActualGroundForcing IU13B.First.Ground ZFSet
variable {s : Ground} {X : Type 1} {Γ : Env s X}

open Membership
open IU13B.Tables

def Params (M : Z) (v : List Z) : Prop := ∀ z ∈ v, z ∈ M

def Separates (M : Z) : Prop :=
  ∀ (v : List Z), Params M v → ∀ φ : Formula, φ.Scoped (v.length + 1) →
  ∀ A ∈ M, ∃ B ∈ M, ∀ x ∈ M, x ∈ B ↔ x ∈ A ∧ φ.Realize M (x :: v)

def Replaces (M : Z) : Prop :=
  ∀ (v : List Z), Params M v → ∀ φ : Formula, φ.Scoped (v.length + 2) →
  ∀ A ∈ M, (∀ x ∈ A, ∃! y, y ∈ M ∧ φ.Realize M (x :: y :: v)) →
  ∃ B ∈ M, ∀ y ∈ M, y ∈ B ↔ ∃ x ∈ A, φ.Realize M (x :: y :: v)

structure Value (s : Ground) (f : ℕ → Z) : Prop where
  inside : ∀ i, f i ∈ s.M
  graph : ∀ {Y : Type 1} {γ : Env s Y} {a z}, N γ a → T γ z →
    D γ (fun w => f (a w) = z w)

theorem Value.pair {f g : ℕ → Z} (hf : Value s f) (hg : Value s g) :
    Value s (fun n => ZFSet.pair (f n) (g n)) := by
  refine ⟨fun n => (s.B.checkFragment s.P).pair (hf.inside n) (hg.inside n),?_⟩
  intro Y γ a z x y
  suffices D γ (fun w => ∃ i : ↥s.M, f (a w) = i.val ∧
      ∃ j : ↥s.M, g (a w) = j.val ∧ ZFSet.pair i.val j.val = z w) by
    refine this.congr fun w => ?_
    constructor
    · rintro ⟨i,h,j,k,l⟩
      rw [h,k,l]
    · exact fun k => ⟨⟨_,hf.inside _⟩,rfl,⟨_,hg.inside _⟩,rfl,k⟩
  apply exO
  apply D.and (hf.graph x.o (lastO _))
  apply exO
  exact (hg.graph x.o.o (lastO _)).and (((lastO γ).o.pair (lastO _)).eq y.o.o)

theorem digits (s : Ground) {f : ℕ → ℕ} (hf : Primrec f) :
    Value s (fun n => digit (f n)) := by
  refine ⟨fun n => s.nat _,?_⟩
  intro Y γ a z x y
  suffices D γ (fun w => ∃ i, f (a w) = i ∧ digit i = z w) by
    exact this.congr fun w => by simp
  apply exN
  exact (compiled s (Primrec.nat_iff.mp hf) x.n (lastN _)).and ((lastN _).t.eq y.n)

theorem width_eq (n : ℕ) : Internal.width n = digit n := by
  apply ZFSet.ext
  intro x
  rw [digit_mem,Internal.width,mem_range]
  exact ⟨fun ⟨i,k⟩ => ⟨_,i.isLt,k⟩,fun ⟨i,h,k⟩ => ⟨⟨i,h⟩,k⟩⟩

theorem widths (s : Ground) {f : ℕ → ℕ} (hf : Primrec f) :
    Value s (fun n => Internal.width (f n)) := by
  simp only [width_eq]
  exact digits _ hf

theorem finite_sample (s : Ground) (n : ℕ) : tape (sample n) ∈ s.M := by
  have fin : Finite {i : ℕ // sample n i = true} := by
    let g : {i : ℕ // sample n i = true} → Fin (n+1) := fun i =>
      ⟨i.val,by
        by_contra h
        have k : n < 2 ^ i.val := lt_trans (Nat.lt_of_succ_le (Nat.le_of_not_lt h))
          (Nat.lt_two_pow_self)
        have eq : n.testBit i.val = true := i.property
        rw [Nat.testBit_lt_two_pow k] at eq
        contradiction⟩
    exact Finite.of_injective g (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  exact finite_range s _ fun _ => s.nat _

theorem bit {x i : X → ℕ} (hx : N Γ x) (hi : N Γ i) :
    D Γ (fun w => sample (x w) (i w) = true) := by
  have h : Primrec₂ (fun a j : ℕ => a / 2 ^ j % 2) :=
    Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst (Numeric.twoPow.comp Primrec.snd))
      (Primrec.const 2)
  suffices D Γ (fun w => ∃ k, (0:ℕ).succ = k ∧ x w / 2 ^ i w % 2 = k) by
    exact this.congr fun w => by simp [sample,Nat.testBit_eq_decide_div_mod_eq]
  apply exN
  exact ((zero _).succ (lastN _)).and (prim2 h _ hx.n hi.n (lastN _))

theorem sample_test {x : X → ℕ} {z : X → Z} (hx : N Γ x) (hz : T Γ z) :
    D Γ (fun w => tape (sample (x w)) = z w) := by
  suffices D Γ (fun w => ∀ i : ↥s.M, i.val ∈ z w ↔
      ∃ j, digit j = i.val ∧ sample (x w) j = true) by
    refine this.congr fun w => ?_
    have m : z w ∈ s.M := hz.choose_spec.2 w |>.1
    constructor
    · intro eq
      apply ZFSet.ext
      intro v
      constructor
      · intro h
        obtain ⟨i,rfl⟩ := mem_range.mp h
        exact (eq ⟨_,s.nat i.val⟩).mpr ⟨_,rfl,i.property⟩
      · intro h
        obtain ⟨j,r,k⟩ := (eq ⟨_,s.P.down m h⟩).mp h
        exact mem_range.mpr ⟨⟨j,k⟩,r⟩
    · intro eq i
      rw [← eq,tape,mem_range]
      exact ⟨fun ⟨j,h⟩ => ⟨_,h,j.property⟩,fun ⟨j,h,k⟩ => ⟨⟨j,k⟩,h⟩⟩
  apply allO
  apply D.iff ((lastO _).mem hz.o)
  apply exN
  exact ((lastN _).t.eq (lastO Γ).n).and (bit hx.o.n (lastN _))

theorem samples (s : Ground) {f : ℕ → ℕ} (hf : Primrec f) :
    Value s (fun n => tape (sample (f n))) := by
  refine ⟨fun _ => finite_sample _ _,?_⟩
  intro Y γ a z x y
  suffices D γ (fun w => ∃ i, f (a w) = i ∧ tape (sample i) = z w) by
    exact this.congr fun w => by simp
  apply exN
  exact (compiled s (Primrec.nat_iff.mp hf) x.n (lastN _)).and (sample_test (lastN _) y.n)

def init (s : Ground) : Env s (ULift.{1} Unit) where
  n := 2
  v _ := [digit 0,omegaSet]
  len _ := rfl
  zero := 0
  zero_lt := by decide
  zero_eq _ := rfl
  om := 1
  om_lt := by decide
  om_eq _ := rfl

theorem params (s : Ground) : Params s.M [digit 0,omegaSet] := by
  simp only [Params,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl)
  · exact s.nat 0
  · exact s.U.omega_mem

theorem image (s : Ground) (sep : Separates s.M) (rep : Replaces s.M)
    {p : ℕ → Prop} {f : ℕ → Z} (hp : PrimrecPred p) (hf : Value s f)
    {A : Z} (ha : ∀ z, z ∈ A ↔ ∃ n, p n ∧ f n = z) : A ∈ s.M := by
  obtain ⟨φ,hφ,kφ⟩ := predicate hp (lastN (init s))
  obtain ⟨ψ,hψ,kψ⟩ := hf.graph (lastN (init s).obj) (lastO (init s)).n
  obtain ⟨D,m,h⟩ := sep _ (params s) φ hφ omegaSet s.U.omega_mem
  have dom (x : Z) : x ∈ D ↔ ∃ i, p i ∧ digit i = x := by
    constructor
    · intro hx
      obtain ⟨a,b⟩ := (h _ (s.P.down m hx)).mp hx
      obtain ⟨i,rfl⟩ := mem_range.mp a
      exact ⟨i,(kφ (⟨()⟩,i)).mp b,rfl⟩
    · rintro ⟨i,g,rfl⟩
      exact (h _ (s.nat i)).mpr ⟨mem_omegaSet i,(kφ (⟨()⟩,i)).mpr g⟩
  have rel (i : ℕ) (y : Z) (hy : y ∈ s.M) :
      ψ.Realize s.M [digit i,y,digit 0,omegaSet] ↔ f i = y :=
    kψ ((⟨()⟩,⟨y,hy⟩),i)
  have total : ∀ x ∈ D, ∃! y, y ∈ s.M ∧ ψ.Realize s.M [x,y,digit 0,omegaSet] := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := (dom x).mp hx
    exact ⟨_,⟨hf.inside i,(rel _ _ (hf.inside i)).mpr rfl⟩,fun y t =>
      ((rel i y t.1).mp t.2).symm⟩
  obtain ⟨B,b,u⟩ := rep _ (params s) ψ hψ D m total
  have eq : A = B := by
    apply ZFSet.ext
    intro z
    rw [ha]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (u _ (hf.inside i)).mpr ⟨_,(dom _).mpr ⟨i,hi,rfl⟩,(rel _ _ (hf.inside i)).mpr rfl⟩
    · intro hz
      have mz := s.P.down b hz
      obtain ⟨x,hx,t⟩ := (u _ mz).mp hz
      obtain ⟨i,k,rfl⟩ := (dom _).mp hx
      exact ⟨i,k,(rel i _ mz).mp t⟩
  rw [eq]
  exact b

end IU13B.Arith
