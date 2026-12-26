import Mathlib.ModelTheory.Semantics

/-! §8.4.2. The semantic statement in the pure language with one membership symbol.
The two external indices of the ZF schemes are formula syntax and parameter arity. -/
open FirstOrder
namespace IU842
universe u

def Printed : Prop :=
  let L : Language.{0,0} := ⟨fun _ => Empty, fun n => PLift (n = 2)⟩
  ∀ (V : Type u) [S : L.Structure V] (z w : V),
    let e := fun x y : V => S.RelMap (n := 2) ⟨rfl⟩ ![x,y]
    let sub := fun a b : V => ∀ x, e x a → e x b
    let up := fun a b c : V => ∀ x, e x c ↔ x = a ∨ x = b
    let succ := fun a b : V => ∀ x, e x b ↔ e x a ∨ x = a
    let ind := fun a : V => e z a ∧ ∀ x, e x a → ∃ y, e y a ∧ succ x y
    let ZF :=
      (∀ x, ¬ e x z) ∧ ind w ∧ (∀ a, ind a → sub w a) ∧
      (∀ a b, sub a b → sub b a → a = b) ∧
      (∀ a b, ∃ c, up a b c) ∧
      (∀ a, ∃ b, ∀ x, e x b ↔ ∃ y, e y a ∧ e x y) ∧
      (∀ a, ∃ b, ∀ x, e x b ↔ sub x a) ∧
      (∀ a, a ≠ z → ∃ x, e x a ∧ ∀ y, e y x → ¬ e y a) ∧
      (∀ (n : ℕ) (φ : L.Formula (Fin (n+2))) (p : Fin n → V) (a : V),
        let r := fun x y : V => φ.Realize (Fin.cons x (Fin.cons y p))
        (∃ b, ∀ x, e x b ↔ e x a ∧ r x x) ∧
        ((∀ x, e x a → ∃! y, r x y) →
          ∃ b, ∀ y, e y b ↔ ∃ x, e x a ∧ r x y))
    let op := fun x y p : V => ∃ a b, up x x a ∧ up x y b ∧ up a b p
    let G := fun g x y : V => ∃ p, e p g ∧ op x y p
    let rel := fun (g : V) (X Y : V → Prop) =>
      ∀ p, e p g → ∃ x y, X x ∧ Y y ∧ op x y p
    let fn := fun (g : V) (X Y : V → Prop) =>
      rel g X Y ∧ ∀ x, X x → ∃! y, G g x y
    let inj := fun (g : V) (X Y : V → Prop) =>
      fn g X Y ∧ ∀ x y a, G g x a → G g y a → x = y
    let N := fun x : V => e x w
    let seq := fun n f : V => fn f (fun i => e i n) N
    let play := seq w
    let hist := fun h : V => ∃ n, N n ∧ seq n h
    let AD := ∀ A : V, rel A play play →
      (∃ t, fn t hist N ∧ ∀ x y, play x → play y →
        (∀ i, N i → ∃ h b, seq i h ∧ sub h y ∧ G t h b ∧ G x i b) → G A x y) ∨
      (∃ t, fn t hist N ∧ ∀ x y, play x → play y →
        (∀ i, N i → ∃ j h b, succ i j ∧ seq j h ∧ sub h x ∧ G t h b ∧ G y i b) →
          ¬ G A x y)
    let ltSize := fun X Y => ∃ g, inj g X Y ∧ ∃ y, Y y ∧ ¬ ∃ x, G g x y
    let box := fun a b p : V => ∃ x y, e x a ∧ e y b ∧ op x y p
    let rat := fun a b : V => N a ∧ N b ∧ b ≠ z
    let cut := fun r : V =>
      rel r N (fun b => N b ∧ b ≠ z) ∧
      (∃ a b, rat a b ∧ ¬ G r a b) ∧
      ∀ a b, rat a b → (G r a b ↔ ∃ c d, G r c d ∧ ltSize (box a d) (box c b))
    let one := fun r : V => cut r ∧ ∀ a b, rat a b → (G r a b ↔ e a b)
    let plus := fun x y r : V => cut r ∧ ∀ a b, rat a b →
      (G r a b ↔ G x a b ∨ G y a b ∨
        ∃ i j m, G x i m ∧ G y j m ∧ ltSize (box a m)
          (fun p => ∃ t, (op z t p ∧ box i b t) ∨ (op w t p ∧ box j b t)))
    let unionSeq := fun f a : V => ∀ x, e x a ↔ ∃ i b, N i ∧ G f i b ∧ e x b
    let law := fun (D : V → Prop) (m : V) =>
      fn m D cut ∧ G m z z ∧
      (∀ a b c x y r, G m a x → G m b y → G m c r →
        (∀ t, e t a → ¬ e t b) → (∀ t, e t c ↔ e t a ∨ e t b) → plus x y r) ∧
      (∀ f a r, fn f N D → unionSeq f a → G m a r →
        (∀ i j b c, e i j → G f i b → G f j c → sub b c) →
        ∀ t, e t r ↔ ∃ i b s, G f i b ∧ G m b s ∧ e t s)
    ZF → AD → ∀ C Y q κ : V, (∀ x, e x C ↔ sub x w) →
      let tape := fun x => e x C
      let allY := fun b => sub b Y
      let opens := fun a : V => sub a C ∧ ∀ x, e x a → ∃ n, N n ∧
        ∀ y, tape y → (∀ i, e i n → (e i x ↔ e i y)) → e y a
      let compact := fun k : V => sub k C ∧
        ∃ b, opens b ∧ ∀ x, e x b ↔ tape x ∧ ¬ e x k
      let sigma := fun a : V =>
        (∀ b, e b a → sub b C) ∧ (∀ b, opens b → e b a) ∧
        (∀ b, e b a → ∃ c, e c a ∧ ∀ x, e x c ↔ tape x ∧ ¬ e x b) ∧
        (∀ f, fn f N (fun b => e b a) → ∃ c, e c a ∧ unionSeq f c)
      let bor := fun b : V => sub b C ∧ ∀ a, sigma a → e b a
      let prob := fun D a m => law D m ∧ ∃ u, one u ∧ G m a u
      let rep := fun m : V => law allY m ∧ ∃ ρ, law bor ρ ∧
        ∀ a r, G m a r → ∃ b c, G ρ b r ∧ G ρ c r ∧
          ∀ x y, G q x y → (e x b → e y a) ∧ (e y a → e x c)
      let leM := fun m t : V => ∀ a r s, G m a r → G t a s → sub r s
      fn q tape (fun y => e y Y) →
      (∀ y, e y Y → (∃ x, G q x y) ∧ ∃ g, inj g (fun x => G q x y) N) →
      prob allY Y κ →
      (∃ R, rep R ∧ leM R κ ∧ ∀ m, rep m → leM m κ → leM m R) ∧
      (∀ τ, prob allY Y τ → (∀ m, rep m → leM m τ → G m Y z) →
        ∀ ρ ε, prob bor C ρ → cut ε → ε ≠ z →
          ∃ k a r s u, compact k ∧ G ρ k r ∧ plus r ε s ∧ one u ∧ sub u s ∧ u ≠ s ∧
            (∀ y, e y a ↔ ∃ x, e x k ∧ G q x y) ∧ G τ a z)

def L : Language.{0,0} := ⟨fun _ => Empty, fun n => PLift (n = 2)⟩
variable {V : Type u} [S : L.Structure V]

def e (x y : V) : Prop := S.RelMap (n := 2) ⟨rfl⟩ ![x,y]
def sub (a b : V) := ∀ x, e x a → e x b
def up (a b c : V) := ∀ x, e x c ↔ x = a ∨ x = b
def succ (a b : V) := ∀ x, e x b ↔ e x a ∨ x = a
def ind (z a : V) := e z a ∧ ∀ x, e x a → ∃ y, e y a ∧ succ x y
def ZF (z w : V) : Prop :=
    (∀ x, ¬ e x z) ∧ ind z w ∧ (∀ a, ind z a → sub w a) ∧
    (∀ a b : V, sub a b → sub b a → a = b) ∧
    (∀ a b : V, ∃ c, up a b c) ∧
    (∀ a : V, ∃ b, ∀ x, e x b ↔ ∃ y, e y a ∧ e x y) ∧
    (∀ a : V, ∃ b, ∀ x, e x b ↔ sub x a) ∧
    (∀ a, a ≠ z → ∃ x, e x a ∧ ∀ y, e y x → ¬ e y a) ∧
    (∀ (n : ℕ) (φ : L.Formula (Fin (n+2))) (p : Fin n → V) (a : V),
      let r := fun x y : V => φ.Realize (Fin.cons x (Fin.cons y p))
      (∃ b, ∀ x, e x b ↔ e x a ∧ r x x) ∧
      ((∀ x, e x a → ∃! y, r x y) →
        ∃ b, ∀ y, e y b ↔ ∃ x, e x a ∧ r x y))

def op (x y p : V) := ∃ a b, up x x a ∧ up x y b ∧ up a b p
def G (g x y : V) := ∃ p, e p g ∧ op x y p
def rel (g : V) (X Y : V → Prop) := ∀ p, e p g → ∃ x y, X x ∧ Y y ∧ op x y p
def fn (g : V) (X Y : V → Prop) := rel g X Y ∧ ∀ x, X x → ∃! y, G g x y
def inj (g : V) (X Y : V → Prop) := fn g X Y ∧ ∀ x y a, G g x a → G g y a → x = y
def N (w x : V) := e x w
def seq (w n f : V) := fn f (fun i => e i n) (N w)
def play (w : V) := seq w w
def hist (w h : V) := ∃ n, N w n ∧ seq w n h
def AD (w : V) :=
  ∀ A : V, rel A (play w) (play w) →
    (∃ t, fn t (hist w) (N w) ∧ ∀ x y, play w x → play w y →
      (∀ i, N w i → ∃ h b, seq w i h ∧ sub h y ∧ G t h b ∧ G x i b) → G A x y) ∨
    (∃ t, fn t (hist w) (N w) ∧ ∀ x y, play w x → play w y →
      (∀ i, N w i → ∃ j h b, succ i j ∧ seq w j h ∧ sub h x ∧ G t h b ∧ G y i b) →
        ¬ G A x y)

def ltSize (X Y : V → Prop) := ∃ g, inj g X Y ∧ ∃ y, Y y ∧ ¬ ∃ x, G g x y
def box (a b p : V) := ∃ x y, e x a ∧ e y b ∧ op x y p
def rat (z w a b : V) := N w a ∧ N w b ∧ b ≠ z
def cut (z w r : V) :=
  rel r (N w) (fun b => N w b ∧ b ≠ z) ∧
  (∃ a b, rat z w a b ∧ ¬ G r a b) ∧
  ∀ a b, rat z w a b → (G r a b ↔ ∃ c d, G r c d ∧ ltSize (box a d) (box c b))
def one (z w r : V) := cut z w r ∧ ∀ a b, rat z w a b → (G r a b ↔ e a b)
def plus (z w x y r : V) := cut z w r ∧ ∀ a b, rat z w a b →
  (G r a b ↔ G x a b ∨ G y a b ∨
    ∃ i j m, G x i m ∧ G y j m ∧ ltSize (box a m)
      (fun p => ∃ t, (op z t p ∧ box i b t) ∨ (op w t p ∧ box j b t)))
def unionSeq (w f a : V) := ∀ x, e x a ↔ ∃ i b, N w i ∧ G f i b ∧ e x b
def law (z w : V) (D : V → Prop) (m : V) :=
  fn m D (cut z w) ∧ G m z z ∧
  (∀ a b c x y r, G m a x → G m b y → G m c r →
    (∀ t, e t a → ¬ e t b) → (∀ t, e t c ↔ e t a ∨ e t b) → plus z w x y r) ∧
  (∀ f a r, fn f (N w) D → unionSeq w f a → G m a r →
    (∀ i j b c, e i j → G f i b → G f j c → sub b c) →
    ∀ t, e t r ↔ ∃ i b s, G f i b ∧ G m b s ∧ e t s)
def opens (w C a : V) := sub a C ∧ ∀ x, e x a → ∃ n, N w n ∧
  ∀ y, e y C → (∀ i, e i n → (e i x ↔ e i y)) → e y a
def compact (w C k : V) := sub k C ∧
  ∃ b, opens w C b ∧ ∀ x, e x b ↔ e x C ∧ ¬ e x k
def sigma (w C a : V) :=
  (∀ b, e b a → sub b C) ∧ (∀ b, opens w C b → e b a) ∧
  (∀ b, e b a → ∃ c, e c a ∧ ∀ x, e x c ↔ e x C ∧ ¬ e x b) ∧
  (∀ f, fn f (N w) (fun b => e b a) → ∃ c, e c a ∧ unionSeq w f c)
def bor (w C b : V) := sub b C ∧ ∀ a, sigma w C a → e b a
def prob (z w : V) (D : V → Prop) (a m : V) := law z w D m ∧ ∃ u, one z w u ∧ G m a u
def allY (Y b : V) := sub b Y
def rep (z w C Y q m : V) := law z w (allY Y) m ∧ ∃ ρ, law z w (bor w C) ρ ∧
  ∀ a r, G m a r → ∃ b c, G ρ b r ∧ G ρ c r ∧
    ∀ x y, G q x y → (e x b → e y a) ∧ (e y a → e x c)
def leM (m t : V) := ∀ a r s, G m a r → G t a s → sub r s
def ontoCount (w Y q : V) :=
  ∀ y, e y Y → (∃ x, G q x y) ∧ ∃ g, inj g (fun x => G q x y) (N w)
def comparison (z w C Y q κ : V) :=
  (∃ R, rep z w C Y q R ∧ leM R κ ∧ ∀ m, rep z w C Y q m → leM m κ → leM m R) ∧
  (∀ τ, prob z w (allY Y) Y τ → (∀ m, rep z w C Y q m → leM m τ → G m Y z) →
    ∀ ρ ε, prob z w (bor w C) C ρ → cut z w ε → ε ≠ z →
      ∃ k a r s u, compact w C k ∧ G ρ k r ∧ plus z w r ε s ∧ one z w u ∧ sub u s ∧ u ≠ s ∧
        (∀ y, e y a ↔ ∃ x, e x k ∧ G q x y) ∧ G τ a z)

theorem printed_def : Printed.{u} =
    (∀ (M : Type u) [L.Structure M] (z w : M),
     ZF z w → AD w → ∀ C Y q κ : M, (∀ x, e x C ↔ sub x w) →
     fn q (fun x => e x C) (fun y => e y Y) → ontoCount w Y q →
     prob z w (allY Y) Y κ → comparison z w C Y q κ) := rfl
end IU842
