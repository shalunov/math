import IU841Attainment

/-! Invariants and Universality, Theorem 8.4.1 (cmp:thm:missingmass).
The relation symbol denotes membership. The variables after the structure are
objects of the same model. All test levels, graphs, cuts, sets, and witnesses
are internal, including the common exceptional set. -/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
theorem IU841_internal_missing_mass
    {M : Type u} [Nonempty M] [Language.graph.Structure M]
    (z o b w C Y q κ O I : M) :
    let E (x y : M) := RelMap adj ![x, y]
    let el (a x : M) := E x a
    let sub (a b : M) := ∀ x, E x a → E x b
    let pset (X a : M) := sub a X
    let spec (a : M) (P : M → Prop) := ∀ x, E x a ↔ P x
    let up (x y a : M) := spec a (fun t => t = x ∨ t = y)
    let op (x y p : M) := ∃ a b, up x x a ∧ up x y b ∧ up a b p
    let ap (r x y : M) := ∃ p, E p r ∧ op x y p
    let rel (D B : M → Prop) (r : M) :=
      ∀ p, E p r → ∃ x y, D x ∧ B y ∧ op x y p
    let fn (D B : M → Prop) (f : M) :=
      rel D B f ∧ ∀ x, D x → ∃! y, B y ∧ ap f x y
    let sc (x y : M) := spec y (fun t => E t x ∨ t = x)
    let indSet (a : M) :=
      E z a ∧ ∀ x, E x a → ∃ y, sc x y ∧ E y a
    let N := el w
    let U := (Set.univ : Set M)
    let ZF :=
      (∀ a b, (∀ x, E x a ↔ E x b) → a = b) ∧
      spec z (fun _ => False) ∧ sc z o ∧ sc o b ∧
      (∀ x y, ∃ a, up x y a) ∧
      (∀ a, ∃ b, spec b (fun x => ∃ t, E t a ∧ E x t)) ∧
      (∀ a, ∃ b, spec b (fun x => sub x a)) ∧
      indSet w ∧ (∀ a, indSet a → sub w a) ∧
      (∀ a, (∃ x, E x a) →
        ∃ x, E x a ∧ ∀ t, E t x → ¬ E t a) ∧
      (∀ P : Set M, U.Definable₁ Language.graph P →
        ∀ a, ∃ b, spec b (fun x => E x a ∧ x ∈ P)) ∧
      (∀ P : Set (M × M), U.Definable₂ Language.graph P →
        ∀ a, (∀ x, E x a → ∃! y, (x,y) ∈ P) →
          ∃ b, spec b (fun y => ∃ x, E x a ∧ (x,y) ∈ P))
    let hist (h : M) := ∃ n, N n ∧ fn (el n) N h
    let AD :=
      ∀ A : M, (∀ x, E x A → fn N N x) →
        ∃ t s : M, sub t w ∧
          (∀ i j, N i → sc i j → (E j t ↔ ¬ E i t)) ∧
          fn hist N s ∧
          ∀ x, fn N N x →
            (∀ n h a, E n t → fn (el n) N h → sub h x →
              ap s h a → ap x n a) →
            (E x A ↔ E z t)
    let na (x y r : M) :=
      N x ∧ N y ∧ N r ∧ ∃ k f, sc y k ∧ fn (el k) N f ∧
        ap f z x ∧ ap f y r ∧
        ∀ i j a d, E i y → sc i j → ap f i a → ap f j d → sc a d
    let step (x n : M) (P : M → M → Prop) :=
      ∃ j a d, sc n j ∧ ap x n a ∧ ap x j d ∧ P a d
    let dbl (x n : M) := step x n (fun a d => na a a d)
    let num (x : M) :=
      fn N N x ∧
      (∀ i, N i → dbl x i ∨
        step x i (fun a d => ∃ k, na a a k ∧ sc k d)) ∧
      (∀ n, N n → ∃ i, N i ∧ sub n i ∧ dbl x i)
    let eps (n x : M) :=
      num x ∧ ap x n o ∧ ∀ i, N i → sub n i → dbl x i
    let le (x y : M) := ∀ i a d, ap x i a → ap y i d → sub a d
    let plus (x y r : M) :=
      num x ∧ num y ∧ num r ∧ ∀ i a d c,
        ap x i a → ap y i d → ap r i c →
          ∃ k, na a d k ∧ (k = c ∨ sc k c)
    let dist (x y d : M) := plus x d y ∨ plus y d x
    let supV (P : M → Prop) (v : M) :=
      num v ∧ (∀ d, P d → le d v) ∧
      ∀ r, num r → (∀ d, P d → le d r) → le v r
    let un (f a : M) := spec a (fun x => ∃ i t, ap f i t ∧ E x t)
    let law (A : M → Prop) (p : M) :=
      fn A num p ∧ ap p z O ∧
      (∀ a d x y, ap p a x → ap p d y → (¬ ∃ i, E i a ∧ E i d) →
        ∃ c r, spec c (fun i => E i a ∨ E i d) ∧
          ap p c r ∧ plus x y r) ∧
      ∀ f, fn N A f →
        (∀ i j a d, E i j → ap f i a → ap f j d → sub a d) →
        ∃ c v, un f c ∧ ap p c v ∧
          supV (fun x => ∃ i a, ap f i a ∧ ap p a x) v
    let prob (X p : M) := law (pset X) p ∧ ap p X I
    let read (p : M) (P : M → Prop) (v : M) :=
      ∃ a, spec a P ∧ ap p a v
    let word (s : M) := ∃ n, N n ∧ fn (el n) (el b) s
    let cyl (s a : M) := spec a (fun x => E x C ∧ sub s x)
    let sigma (F : M) :=
      (∀ a, E a F → sub a C) ∧
      (∀ s, word s → ∃ a, E a F ∧ cyl s a) ∧
      (∀ a, E a F → ∃ d, E d F ∧
        spec d (fun x => E x C ∧ ¬ E x a)) ∧
      ∀ f, fn N (el F) f → ∃ a, E a F ∧ un f a
    let bor (a : M) := sub a C ∧ ∀ F, sigma F → E a F
    let compact (a : M) :=
      sub a C ∧ ∀ x, E x C → ¬ E x a →
        ∃ s, word s ∧ sub s x ∧ ∀ y, E y a → ¬ sub s y
    let fair (L : M) :=
      prob C L ∧ ∀ n s, N n → fn (el n) (el b) s →
        ∃ a d, cyl s a ∧ ap L a d ∧ eps n d
    let represented (p : M) :=
      law (pset Y) p ∧ ∃ r, law bor r ∧ ∀ a v, ap p a v →
        ∃ l h, ap r l v ∧ ap r h v ∧
          (∀ x, E x l → ∃ y, ap q x y ∧ E y a) ∧
          (∀ x y, ap q x y → E y a → E x h)
    let below (p K : M) :=
      ∀ a x y, ap p a x → ap K a y → le x y
    let cap (K r : M) :=
      law bor r ∧ ∀ a, compact a →
        ∃ x y, ap r a x ∧
          read K (fun t => ∃ i, E i a ∧ ap q i t) y ∧ le x y
    let tv (K p d : M) :=
      supV (fun t => ∃ a x y, ap K a x ∧ ap p a y ∧ dist x y t) d
    let lower (X p f n r : M) :=
      num r ∧ ∃ m k s v, ap I n m ∧ sc m k ∧ fn (el k) num s ∧
        ap s z O ∧ ap s m v ∧
        (∀ i, E i m → ∃ j a d t, sc i j ∧ ap s i a ∧ ap s j d ∧
          read p (fun x => E x X ∧
            ∃ y h, ap f x y ∧ ap y n h ∧ E i h) t ∧
          plus a t d) ∧
        ∀ i j a, na n i j → ap v i a → ap r j a
    let integral (X p : M) (F : M → M → Prop) (v : M) :=
      ∃ f, fn (el X) num f ∧
        (∀ x y, E x X → (ap f x y ↔ F x y)) ∧
        supV (fun r => ∃ n, N n ∧ lower X p f n r) v
    let gap (L K H d : M) :=
      ∃ a c, integral C L (fun x => read K (ap H x)) a ∧
        integral Y K (fun y => read L (fun x => ap H x y)) c ∧
        dist a c d
    let rect (a x y : M) :=
      ∃ s t, ap a s t ∧ sub s x ∧ sub t y
    let test (L T : M) :=
      fn N (rel word word) T ∧ ∀ n a y,
        ap T n a → n ≠ z → E y C →
          ∃ d v, read L (fun x => E x C ∧ rect a x y) d ∧
            eps n v ∧ le d v
    let hit (T x y : M) :=
      ∃ t, ap q t y ∧ ∀ n a, ap T n a → n ≠ z → rect a x t
    let score (L K T : M) :=
      integral C L (fun x => read K (hit T x))
    let result (L T D Z K : M) :=
      ∃ R m d, represented R ∧ below R K ∧
        (∀ p, represented p → below p K → below p R) ∧
        (∀ a v, ap R a v →
          read K (fun y => E y a ∧ ¬ E y D) v) ∧
        ap R Y m ∧ plus m d I ∧
        (∃ r, cap K r ∧ ap r C m) ∧
        (∀ r, cap K r → ∃ v, ap r C v ∧ le v m) ∧
        (∃ p, prob Y p ∧ represented p ∧ tv K p d) ∧
        (∀ p, prob Y p → represented p →
          ∃ v, tv K p v ∧ le d v) ∧
        (∃ H, rel (el C) (el Y) H ∧ gap L K H d) ∧
        (∀ H, rel (el C) (el Y) H →
          ∃ v, gap L K H v ∧ le v d) ∧
        score L K T d ∧
        (∀ V, test L V → ∃ v, score L K V v ∧ le v d) ∧
        ∀ x, E x C → ¬ E x Z →
          read K (fun y => E y Y ∧ ¬ (hit T x y ↔ E y D)) O
    ZF → AD → spec C (fn N (el b)) →
      num O → (∀ n, N n → ap O n z) → eps z I →
      fn (el C) (el Y) q →
      (∀ y, E y Y → (∃ x, ap q x y) ∧
        ∃ f, fn (fun x => ap q x y) N f ∧
          ∀ x t n, ap f x n → ap f t n → x = t) →
      prob Y κ →
      ∃ L T D Z, fair L ∧ test L T ∧ sub D Y ∧ bor Z ∧ ap L Z O ∧
        result L T D Z κ ∧
        ∀ η, prob Y η → (∀ a, ap κ a O → ap η a O) →
          result L T D Z η :=
  fun ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂⟩ ad cantor zero digits unit map fibres prior =>
    IU841.Link.missingMass (d := ⟨z,o,b,w,C,Y,q,O,I⟩) (K := κ)
      ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂⟩,
        ad,cantor,zero,digits,unit,map,fibres,prior⟩
