import CohenModel
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u

namespace IU874
def Printed : Prop :=
  ∀ (M : Sets.{u})
    (_ext : ∀ a b, (∀ x, M.mem x a ↔ M.mem x b) → a = b)
    (_empty_spec : ∀ x, ¬ M.mem x M.empty)
    (_pair_spec : ∀ a b x, M.mem x (M.pair a b) ↔ x = a ∨ x = b)
    (_union_spec : ∀ a x, M.mem x (M.sUnion a) ↔
      ∃ b, M.mem b a ∧ M.mem x b)
    (_power_spec : ∀ a x, M.mem x (M.power a) ↔ M.sub x a)
    (_infinity : M.inductiveSet M.omega ∧
      ∀ a, M.inductiveSet a → M.sub M.omega a)
    (_foundation : ∀ a, a ≠ M.empty →
      ∃ b, M.mem b a ∧ ∀ x, M.mem x b → ¬ M.mem x a)
    (_separation : ∀ (p : Formula) (s : Nat → M.obj) a,
      ∃ b, ∀ x, M.mem x b ↔
        M.mem x a ∧ p.holds M.mem (push x s))
    (_replacement : ∀ (p : Formula) (s : Nat → M.obj) a,
      (∀ x, M.mem x a → ∃ y,
        p.holds M.mem (push y (push x s)) ∧
        ∀ z, p.holds M.mem (push z (push x s)) → z = y) →
      ∃ b, ∀ y, M.mem y b ↔
        ∃ x, M.mem x a ∧ p.holds M.mem (push y (push x s)))
    (_application : ∀ f x y, M.atPair f x y →
      (∀ z, M.atPair f x z → z = y) → M.app f x = y),
    let N := M.omega
    let Z := M.empty
    let B := M.two
    let maps := fun (A D E : M.obj) =>
      ∀ f, M.mem f E ↔ M.Map f A D
    let initial := fun (x y n : M.obj) =>
      ∀ j, M.mem j n → M.app x j = M.app y j
    let turn := fun (n i : M.obj) =>
      ∃ v, M.Map v (M.succ n) B ∧ M.app v Z = Z ∧
        (∀ j, M.mem j n →
          M.app v j ≠ M.app v (M.succ j)) ∧ M.app v n = i
    let AD := ∀ A : M.obj,
      (∀ p, M.mem p A → M.Map p N N) →
      ∃ i H σ, M.mem i B ∧
        (∀ s, M.mem s H ↔ ∃ n, M.mem n N ∧ M.Map s n N) ∧
        M.Map σ H N ∧
        ∀ p, M.Map p N N →
          (∀ n, M.mem n N → turn n i →
            ∀ s, M.Map s n N → initial s p n →
              M.app p n = M.app σ s) →
          (M.mem p A ↔ i = Z)
    AD →
    ∃ C dbl, maps N B C ∧ M.Map dbl N N ∧
      M.app dbl Z = Z ∧
      (∀ n, M.mem n N →
        M.app dbl (M.succ n) = M.succ (M.succ (M.app dbl n))) ∧
    let join := fun (x y w : M.obj) =>
      M.mem w C ∧ ∀ n, M.mem n N →
        M.app w (M.app dbl n) = M.app x n ∧
        M.app w (M.succ (M.app dbl n)) = M.app y n
    let red := fun (x y : M.obj) =>
      ∃ k l op reg yes no R,
        M.mem k N ∧ k ≠ Z ∧ M.mem l N ∧
        M.Map op l (M.succ B) ∧ M.Map reg l k ∧
        M.Map yes l (M.succ l) ∧ M.Map no l (M.succ l) ∧
        maps k N R ∧
        ∀ n, M.mem n N →
          ∃ t pc st,
            M.mem t N ∧ M.Map pc (M.succ t) (M.succ l) ∧
            M.Map st (M.succ t) R ∧ M.app pc Z = Z ∧
            M.app (M.app st Z) Z = n ∧
            (∀ j, M.mem j k → j ≠ Z →
              M.app (M.app st Z) j = Z) ∧
            M.app pc t = l ∧
            M.app (M.app st t) Z = M.app x n ∧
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
              ((M.app op p = Z ∧ b = M.succ a ∧ q = M.app yes p) ∨
               (M.app op p = M.one ∧
                 ((a = Z ∧ b = Z ∧ q = M.app no p) ∨
                  (a = M.succ b ∧ q = M.app yes p))) ∨
               (M.app op p = B ∧ a = b ∧
                 ((M.app y a = M.one ∧ q = M.app yes p) ∨
                  (M.app y a = Z ∧ q = M.app no p))))
    let eqdeg := fun (x y : M.obj) => red x y ∧ red y x
    let deg := fun (d : M.obj) =>
      ∃ x, M.mem x C ∧
        ∀ y, M.mem y d ↔ M.mem y C ∧ eqdeg x y
    let tuple := fun (I x : M.obj) =>
      M.Map x I (M.power C) ∧
        ∀ i, M.mem i I → deg (M.app x i)
    let finite := fun (I : M.obj) =>
      ∃ n, M.mem n N ∧ M.Equinum I n
    let action := fun (I a G : M.obj) =>
      M.Map a I C ∧
      (∃ e, M.mem e G ∧ ∀ i, M.mem i I → M.app e i = i) ∧
      (∀ g, M.mem g G →
        M.Map g I I ∧ M.InjOn g I ∧ M.Onto g I I ∧
        (∀ i, M.mem i I → eqdeg (M.app a i) (M.app a (M.app g i))) ∧
        (∀ h, M.mem h G → ∃ f, M.mem f G ∧
          ∀ i, M.mem i I → M.app f i = M.app g (M.app h i)))
    let uf := fun (S V : M.obj) =>
      M.sub V (M.power S) ∧ M.mem S V ∧ ¬ M.mem Z V ∧
      (∀ A D, M.sub A D → M.sub D S →
        M.mem A V → M.mem D V) ∧
      (∀ A D, M.mem A V → M.mem D V →
        ∃ E, M.mem E V ∧ ∀ x, M.mem x E ↔ M.mem x A ∧ M.mem x D) ∧
      (∀ A, M.sub A S → M.mem A V ∨
        ∃ D, M.mem D V ∧ ∀ x, M.mem x D ↔ M.mem x S ∧ ¬ M.mem x A)
    let rk := fun (X W S V : M.obj) =>
      ∃ f, M.Map f S X ∧ ∀ A, M.sub A X →
        (M.mem A W ↔ ∃ E, M.mem E V ∧
          ∀ s, M.mem s S → (M.mem s E ↔ M.mem (M.app f s) A))
    let orbit := fun (I G x o : M.obj) =>
      ∀ y, M.mem y o ↔ tuple I y ∧ ∃ g, M.mem g G ∧
        ∀ i, M.mem i I → M.app y i = M.app x (M.app g i)
    let same := fun (I z w n : M.obj) =>
      ∀ i, M.mem i I → initial (M.app z i) (M.app w i) n
    let law := fun (I a G Q W : M.obj) =>
      (∀ o, M.mem o Q ↔ ∃ x, tuple I x ∧ orbit I G x o) ∧
      uf Q W ∧
      ∀ D, M.sub D Q →
        (M.mem D W ↔ ∀ k, M.mem k N →
          ∃ U,
            (∀ z, M.mem z U →
              M.Map z I C ∧ ∃ n, M.mem n N ∧
                ∀ w, M.Map w I C → same I z w n → M.mem w U) ∧
            (∀ n, M.mem n N →
              ∃ E F A, maps n B E ∧ maps I E F ∧
                (∀ p, M.mem p A ↔ ∃ w t,
                  M.mem w F ∧ M.Map t k B ∧
                  (∀ z, M.Map z I C → same I z w n → M.mem z U) ∧
                  p = M.ordered w t) ∧ M.AtMost A F) ∧
            ∀ z, M.Map z I C → ¬ M.mem z U →
              ∃ o x, M.mem o D ∧ M.mem x o ∧
                ∀ i, M.mem i I → ∃ w,
                  join (M.app a i) (M.app z i) w ∧
                  M.mem w (M.app x i))
    let prodRK := fun (Y W S V X P : M.obj) =>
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
    ∀ I J a b G H S V,
      finite I → finite J → action I a G → action J b H → uf S V →
      ∃ X P Y W, law I a G X P ∧ law J b H Y W ∧
      (prodRK Y W S V X P ↔
        ∃ U K L δ,
          M.sub U I ∧ M.sub K J ∧
          (∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K) ∧
          M.Map δ U K ∧ M.Onto δ U K ∧
          (∀ g, M.mem g G → ∀ i, M.mem i I →
            (M.mem i U ↔ M.mem (M.app g i) U)) ∧
          (∀ i, M.mem i U →
            red (M.app a i) (M.app b (M.app δ i))) ∧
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
            law L bL F Q R ∧ rk Q R S V)

#check Printed
#print axioms Printed
end IU874
