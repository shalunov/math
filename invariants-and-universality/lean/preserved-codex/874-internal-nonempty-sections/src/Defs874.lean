import Head874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u

namespace IU874

structure ZF (M : Sets.{u}) : Prop where
    ext : ∀ a b, (∀ x, M.mem x a ↔ M.mem x b) → a = b
    empty_spec : ∀ x, ¬ M.mem x M.empty
    pair_spec : ∀ a b x, M.mem x (M.pair a b) ↔ x = a ∨ x = b
    union_spec : ∀ a x, M.mem x (M.sUnion a) ↔
      ∃ b, M.mem b a ∧ M.mem x b
    power_spec : ∀ a x, M.mem x (M.power a) ↔ M.sub x a
    infinity : M.inductiveSet M.omega ∧
      ∀ a, M.inductiveSet a → M.sub M.omega a
    foundation : ∀ a, a ≠ M.empty →
      ∃ b, M.mem b a ∧ ∀ x, M.mem x b → ¬ M.mem x a
    separation : ∀ (p : Formula) (s : Nat → M.obj) a,
      ∃ b, ∀ x, M.mem x b ↔
        M.mem x a ∧ p.holds M.mem (push x s)
    replacement : ∀ (p : Formula) (s : Nat → M.obj) a,
      (∀ x, M.mem x a → ∃ y,
        p.holds M.mem (push y (push x s)) ∧
        ∀ z, p.holds M.mem (push z (push x s)) → z = y) →
      ∃ b, ∀ y, M.mem y b ↔
        ∃ x, M.mem x a ∧ p.holds M.mem (push y (push x s))
    application : ∀ f x y, M.atPair f x y →
      (∀ z, M.atPair f x z → z = y) → M.app f x = y

variable (M : Sets.{u})

def maps (A D E : M.obj) : Prop :=
  ∀ f, M.mem f E ↔ M.Map f A D

def initial (x y n : M.obj) : Prop :=
  ∀ j, M.mem j n → M.app x j = M.app y j

def turn (n i : M.obj) : Prop :=
  ∃ v, M.Map v (M.succ n) M.two ∧ M.app v M.empty = M.empty ∧
    (∀ j, M.mem j n →
      M.app v j ≠ M.app v (M.succ j)) ∧ M.app v n = i

def AD : Prop :=
  ∀ A : M.obj,
  (∀ p, M.mem p A → M.Map p M.omega M.omega) →
  ∃ i H σ, M.mem i M.two ∧
    (∀ s, M.mem s H ↔ ∃ n, M.mem n M.omega ∧ M.Map s n M.omega) ∧
    M.Map σ H M.omega ∧
    ∀ p, M.Map p M.omega M.omega →
      (∀ n, M.mem n M.omega → turn M n i →
        ∀ s, M.Map s n M.omega → initial M s p n →
          M.app p n = M.app σ s) →
      (M.mem p A ↔ i = M.empty)

def join (C dbl x y w : M.obj) : Prop :=
  M.mem w C ∧ ∀ n, M.mem n M.omega →
    M.app w (M.app dbl n) = M.app x n ∧
    M.app w (M.succ (M.app dbl n)) = M.app y n

def red (x y : M.obj) : Prop :=
  ∃ k l op reg yes no R,
    M.mem k M.omega ∧ k ≠ M.empty ∧ M.mem l M.omega ∧
    M.Map op l (M.succ M.two) ∧ M.Map reg l k ∧
    M.Map yes l (M.succ l) ∧ M.Map no l (M.succ l) ∧
    maps M k M.omega R ∧
    ∀ n, M.mem n M.omega →
      ∃ t pc st,
        M.mem t M.omega ∧ M.Map pc (M.succ t) (M.succ l) ∧
        M.Map st (M.succ t) R ∧ M.app pc M.empty = M.empty ∧
        M.app (M.app st M.empty) M.empty = n ∧
        (∀ j, M.mem j k → j ≠ M.empty →
          M.app (M.app st M.empty) j = M.empty) ∧
        M.app pc t = l ∧
        M.app (M.app st t) M.empty = M.app x n ∧
        ∀ j, M.mem j t →
          let p := M.app pc j
          let q := M.app pc (M.succ j)
          let r := M.app reg p
          let v := M.app st j
          let w := M.app st (M.succ j)
          let a := M.app v r
          let b := M.app w r
          M.mem p l ∧
          (∀ i, M.mem i k → i ≠ r → M.app v i = M.app w i) ∧
          ((M.app op p = M.empty ∧ b = M.succ a ∧ q = M.app yes p) ∨
           (M.app op p = M.one ∧
             ((a = M.empty ∧ b = M.empty ∧ q = M.app no p) ∨
              (a = M.succ b ∧ q = M.app yes p))) ∨
           (M.app op p = M.two ∧ a = b ∧
             ((M.app y a = M.one ∧ q = M.app yes p) ∨
              (M.app y a = M.empty ∧ q = M.app no p))))

def eqdeg (x y : M.obj) : Prop :=
  red M x y ∧ red M y x

def deg (C d : M.obj) : Prop :=
  ∃ x, M.mem x C ∧
    ∀ y, M.mem y d ↔ M.mem y C ∧ eqdeg M x y

def tuple (C I x : M.obj) : Prop :=
  M.Map x I (M.power C) ∧
    ∀ i, M.mem i I → deg M C (M.app x i)

def finite (I : M.obj) : Prop :=
  ∃ n, M.mem n M.omega ∧ M.Equinum I n

def action (C I a G : M.obj) : Prop :=
  M.Map a I C ∧
  (∃ e, M.mem e G ∧ ∀ i, M.mem i I → M.app e i = i) ∧
  (∀ g, M.mem g G →
    M.Map g I I ∧ M.InjOn g I ∧ M.Onto g I I ∧
    (∀ i, M.mem i I → eqdeg M (M.app a i) (M.app a (M.app g i))) ∧
    (∀ h, M.mem h G → ∃ f, M.mem f G ∧
      ∀ i, M.mem i I → M.app f i = M.app g (M.app h i)))

def uf (S V : M.obj) : Prop :=
  M.sub V (M.power S) ∧ M.mem S V ∧ ¬ M.mem M.empty V ∧
  (∀ A D, M.sub A D → M.sub D S →
    M.mem A V → M.mem D V) ∧
  (∀ A D, M.mem A V → M.mem D V →
    ∃ E, M.mem E V ∧ ∀ x, M.mem x E ↔ M.mem x A ∧ M.mem x D) ∧
  (∀ A, M.sub A S → M.mem A V ∨
    ∃ D, M.mem D V ∧ ∀ x, M.mem x D ↔ M.mem x S ∧ ¬ M.mem x A)

def rk (X W S V : M.obj) : Prop :=
  ∃ f, M.Map f S X ∧ ∀ A, M.sub A X →
    (M.mem A W ↔ ∃ E, M.mem E V ∧
      ∀ s, M.mem s S → (M.mem s E ↔ M.mem (M.app f s) A))

def orbit (C I G x o : M.obj) : Prop :=
  ∀ y, M.mem y o ↔ tuple M C I y ∧ ∃ g, M.mem g G ∧
    ∀ i, M.mem i I → M.app y i = M.app x (M.app g i)

def same (I z w n : M.obj) : Prop :=
  ∀ i, M.mem i I → initial M (M.app z i) (M.app w i) n

def law (C dbl I a G Q W : M.obj) : Prop :=
  (∀ o, M.mem o Q ↔ ∃ x, tuple M C I x ∧ orbit M C I G x o) ∧
  uf M Q W ∧
  ∀ D, M.sub D Q →
    (M.mem D W ↔ ∀ k, M.mem k M.omega →
      ∃ U,
        (∀ z, M.mem z U →
          M.Map z I C ∧ ∃ n, M.mem n M.omega ∧
            ∀ w, M.Map w I C → same M I z w n → M.mem w U) ∧
        (∀ n, M.mem n M.omega →
          ∃ E F A, maps M n M.two E ∧ maps M I E F ∧
            (∀ p, M.mem p A ↔ ∃ w t,
              M.mem w F ∧ M.Map t k M.two ∧
              (∀ z, M.Map z I C → same M I z w n → M.mem z U) ∧
              p = M.ordered w t) ∧ M.AtMost A F) ∧
        ∀ z, M.Map z I C → ¬ M.mem z U →
          ∃ o x, M.mem o D ∧ M.mem x o ∧
            ∀ i, M.mem i I → ∃ w,
              join M C dbl (M.app a i) (M.app z i) w ∧
              M.mem w (M.app x i))

def prodRK (Y W S V X P : M.obj) : Prop :=
  ∃ T f,
    (∀ t, M.mem t T ↔ ∃ s x,
       M.mem s S ∧ M.mem x X ∧ t = M.ordered s x) ∧
    M.Map f T Y ∧
    ∀ A, M.sub A Y →
      (M.mem A W ↔ ∃ E, M.mem E V ∧
        ∀ s, M.mem s S →
          (M.mem s E ↔ ∃ D, M.mem D P ∧
            ∀ x, M.mem x X →
              (M.mem x D ↔ M.mem (M.app f (M.ordered s x)) A)))

def conclusion (C dbl : M.obj) : Prop :=
  ∀ I J a b G H S V,
    finite M I → finite M J → action M C I a G → action M C J b H → uf M S V →
    ∃ X P Y W, law M C dbl I a G X P ∧ law M C dbl J b H Y W ∧
    (prodRK M Y W S V X P ↔
      ∃ U K L δ,
        M.sub U I ∧ M.sub K J ∧
        (∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K) ∧
        M.Map δ U K ∧ M.Onto δ U K ∧
        (∀ g, M.mem g G → ∀ i, M.mem i I →
          (M.mem i U ↔ M.mem (M.app g i) U)) ∧
        (∀ i, M.mem i U →
          red M (M.app a i) (M.app b (M.app δ i))) ∧
        (∀ g, M.mem g G →
          ∃ h, M.mem h H ∧
            (∀ j, M.mem j L → M.app h j = j) ∧
            ∀ i, M.mem i U →
              M.app δ (M.app g i) = M.app h (M.app δ i)) ∧
        ∃ F bL Q R,
          (∀ p, M.mem p F ↔ M.Map p L L ∧
            ∃ h, M.mem h H ∧
              (∀ j, M.mem j K → M.app h j = j) ∧
              ∀ j, M.mem j L → M.app p j = M.app h j) ∧
          M.Map bL L C ∧
          (∀ j, M.mem j L → M.app bL j = M.app b j) ∧
          law M C dbl L bL F Q R ∧ rk M Q R S V)

def doubling (dbl : M.obj) : Prop :=
  M.Map dbl M.omega M.omega ∧ M.app dbl M.empty = M.empty ∧
  (∀ n, M.mem n M.omega → M.app dbl (M.succ n) = M.succ (M.succ (M.app dbl n)))

def Claim : Prop := ∀ (A : Sets.{u}), ZF A → AD A → ∃ C dbl, maps A A.omega A.two C ∧ doubling A dbl ∧ conclusion A C dbl

theorem claim_iff_printed : Claim.{u} ↔ Printed.{u} := by
  constructor
  · intro h A z1 z2 z3 z4 z5 z6 z7 z8 z9 z10
    dsimp only
    intro ad
    obtain ⟨C, d, hc, ⟨f, g, l⟩, q⟩ :=
      h A ⟨z1,z2,z3,z4,z5,z6,z7,z8,z9,z10⟩ ad
    exact ⟨C, d, hc, f, g, l, q⟩
  · intro h A z ad
    obtain ⟨C, d, hc, f, g, l, q⟩ :=
      h A z.ext z.empty_spec z.pair_spec z.union_spec z.power_spec z.infinity
        z.foundation z.separation z.replacement z.application ad
    exact ⟨C, d, hc, ⟨f, g, l⟩, q⟩

#print axioms claim_iff_printed
end IU874
