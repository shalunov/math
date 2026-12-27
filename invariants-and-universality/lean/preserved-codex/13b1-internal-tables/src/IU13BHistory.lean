import IU13BFormulae

/-! Finite recursion witnesses, in the very ground where the formulas
are interpreted. The witness is just a graph over a finite ordinal. -/
noncomputable section
namespace IU13B.Arith
open IUActualGroundForcing IU13B.First.Ground ZFSet
variable {s : Ground} {X : Type 1} {Γ : Env s X}

def Unary (g : Ground) (f : ℕ → ℕ) : Prop :=
  ∀ {Y : Type 1} {γ : Env g Y} {x y}, N γ x → N γ y → D γ (fun w => f (x w) = y w)

def Binary (g : Ground) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ {Y : Type 1} {γ : Env g Y} {x y z}, N γ x → N γ y → N γ z →
    D γ (fun w => f (x w) (y w) = z w)

def Ternary (g : Ground) (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {Y : Type 1} {γ : Env g Y} {x y z a}, N γ x → N γ y → N γ z → N γ a →
    D γ (fun w => f (x w) (y w) (z w) = a w)

def line (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℕ) (a : ℕ) : ℕ → ℕ :=
  Nat.rec (f a) (g a)

def atPos (H : Z) (i x : ℕ) := pair (digit i) (digit x) ∈ H

def History (s : Ground) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℕ) (a n z : ℕ) :=
  ∃ H : ↥s.M, (∃ u, f a = u ∧ atPos H 0 u) ∧
    (∀ i, i < n → ∀ x, atPos H i x → ∃ j, i.succ = j ∧ ∃ y, g a i x = y ∧ atPos H j y) ∧
    ∀ t, atPos H n t → t = z

theorem finite_range (s : Ground) {A : Type} [Finite A] (f : A → Z)
    (h : ∀ a, f a ∈ s.M) : range f ∈ s.M := by
  let u := fun a : ULift.{1} A => f a.down
  have m := Tables.range_in s.P s.B s.U u (fun a => h a.down)
  have e : range f = range u := by
    apply ZFSet.ext
    intro z
    rw [mem_range,mem_range]
    exact ⟨fun ⟨a,l⟩ => ⟨⟨a⟩,l⟩, fun ⟨a,l⟩ => ⟨a.down,l⟩⟩
  rw [e]
  exact m

theorem history (s : Ground) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℕ) (a n z : ℕ) :
    line f g a n = z ↔ History s f g a n z := by
  constructor
  · intro e
    let h : Fin (n+1) → Z := fun i => pair (digit i.val) (digit (line f g a i.val))
    have m : range h ∈ s.M := finite_range s h fun i =>
      (s.B.checkFragment s.P).pair (s.nat _) (s.nat _)
    have read (i u : ℕ) : atPos (range h) i u ↔ i ≤ n ∧ line f g a i = u := by
      constructor
      · intro k
        obtain ⟨j,r⟩ := mem_range.mp k
        obtain ⟨l,v⟩ := pair_inj.mp r
        obtain rfl := digit_inj l
        exact ⟨Nat.le_of_lt_succ j.isLt,digit_inj v⟩
      · rintro ⟨l,rfl⟩
        exact mem_range.mpr ⟨⟨_,Nat.lt_succ_of_le l⟩,rfl⟩
    refine ⟨⟨_,m⟩,⟨_,rfl,(read _ _).mpr ⟨Nat.zero_le _,rfl⟩⟩,?_,?_⟩
    · intro i hi x hx
      obtain rfl := ((read _ _).mp hx).2
      exact ⟨_,rfl,_,rfl,(read _ _).mpr ⟨hi,rfl⟩⟩
    · exact fun t ht => ((read n t).mp ht).2.symm.trans e
  · rintro ⟨H,⟨u,rfl,h⟩,step,final⟩
    have all (i : ℕ) (k : i ≤ n) : atPos H i (line f g a i) := by
      induction i with
      | zero => exact h
      | succ i ih =>
        obtain ⟨_,rfl,_,rfl,hx⟩ := step i k _ (ih (Nat.le_of_succ_le k))
        exact hx
    exact final _ (all _ le_rfl)

theorem pos {i u : X → ℕ} {H : X → Z} (h : T Γ H) (a : N Γ i) (b : N Γ u) :
    D Γ (fun w => atPos (H w) (i w) (u w)) := (a.t.pair b.t).mem h

theorem iteration {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ → ℕ}
    (hf : Unary s f) (hg : Ternary s g) : Binary s (line f g) := by
  intro Y γ x y z a n b
  suffices D γ (fun w => History s f g (x w) (y w) (z w)) from
    this.congr fun _ => (history _ _ _ _ _ _).symm
  unfold History
  apply exO
  have H := lastO γ
  apply D.and
  · apply exN
    exact (hf a.o.n (lastN _)).and (pos H.n (zero _) (lastN _))
  apply D.and
  · apply allN
    apply D.imp ((lastN _).lt n.o.n)
    apply allN
    apply D.imp (pos H.n.n (lastN γ.obj).n (lastN _))
    apply exN
    apply D.and ((lastN γ.obj).n.n.succ (lastN _))
    apply exN
    exact (hg a.o.n.n.n.n (lastN γ.obj).n.n.n (lastN γ.obj.num).n.n (lastN _)).and
      (pos H.n.n.n.n (lastN γ.obj.num.num).n (lastN _))
  · apply allN
    exact (pos H.n n.o.n (lastN _)).imp ((lastN _).eq b.o.n)

theorem plus (s : Ground) : Binary s (· + ·) := by
  have h : Binary s (line id (fun _ _ t => t.succ)) :=
    iteration (fun a b => a.eq b) (fun _ _ a b => a.succ b)
  have eq : line id (fun _ _ t => t.succ) = (· + ·) := by
    funext a b
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg Nat.succ ih
  rw [← eq]
  exact @h

theorem times (s : Ground) : Binary s (· * ·) := by
  have h : Binary s (line (fun _ => 0) (fun a _ t => t+a)) :=
    iteration (fun _ b => (zero _).eq b) (fun a _ t b => plus s t a b)
  have eq : line (fun _ => 0) (fun a _ t => t+a) = (· * ·) := by
    funext a b
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg (· + a) ih
  rw [← eq]
  exact @h

end IU13B.Arith
