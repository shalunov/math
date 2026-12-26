import IU823Join
/-!
§8.8.1. All sets, maps, lists, covers and ultrafilters are objects of the
same arbitrary model. "read" is the unique graph value from IU823Sem.
No evaluation axiom about the unrelated skolem symbol Sets.app is used.
-/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable (M)

def cut (X : M.obj) (p : M.obj → Prop) :=
  pick M.empty fun s => ∀ x, M.mem x s ↔ M.mem x X ∧ p x

def graphOn (X : M.obj) (g : M.obj → M.obj) :=
  pick M.empty fun s => ∀ t, M.mem t s ↔ ∃ x, M.mem x X ∧ t = M.ordered x (g x)

def Maps (X Y f : M.obj) :=
  (∀ t, M.mem t f ↔ ∃ x, M.mem x X ∧ t = M.ordered x (read M f x)) ∧
  ∀ x, M.mem x X → M.mem (read M f x) Y

def cross (X Y : M.obj) :=
  cut M (M.power (M.power (M.sUnion (M.pair X Y)))) fun t =>
    ∃ x y, M.mem x X ∧ M.mem y Y ∧ t = M.ordered x y

def arrows (X Y : M.obj) := cut M (M.power (cross M X Y)) (Maps M X Y)

def degrees := cut M (M.power (M.power M.omega)) fun d => ∃ r : Real M, d = degree r

def lists (I a : M.obj) :=
  (I = M.omega ∨ M.mem I M.omega) ∧ Maps M I (M.power M.omega) a

def vectors (I : M.obj) := arrows M I (degrees M)

/-- A code O is read by the tagged finite words it contains.
A length-n word is a subset of the internal n, storing its one bits. -/
def extendsWord (x s : M.obj) (n : N M) :=
  M.sub s n.v ∧ ∀ i, M.mem i n.v → (M.mem i x ↔ M.mem i s)

def hit (O x : M.obj) (n : N M) :=
  ∃ s, M.mem (M.ordered n.v s) O ∧ extendsWord M x s n

def seen (O x : M.obj) (n : N M) :=
  M.sub x n.v ∧ ∃ i : N M, i ≤ n ∧ hit M O x i

/-- Open measure ≤ 2^(-k). At every level k+m, the accepted words
inject into all length-m words. Each injection is internal. -/
def budget (O : M.obj) (k : N M) :=
  ∀ m : N M, ∃ f,
    (∀ w, seen M O w (plus k m) → M.sub (read M f w) m.v) ∧
    ∀ v w, seen M O v (plus k m) → seen M O w (plus k m) →
      read M f v = read M f w → v = w

/-- Outer-null complement, with no restriction on the event. -/
def Fair (p : Real M → Prop) :=
  ∀ k : N M, ∃ O, budget M O k ∧ ∀ z : Real M, ¬ p z → ∃ n, hit M O z.v n

def row (z : Real M) (i : N M) :=
  view M (cut M M.omega fun j => M.mem (cp i (asN M j)).v z.v)

def vector (I a : M.obj) (z : Real M) :=
  graphOn M I fun i => degree (join (view M (read M a i)) (row M z (asN M i)))

def cones (p : M.obj → Prop) :=
  ∃ b : Real M, ∀ x : Real M, TLe b x → p (degree x)

def martin := cut M (M.power (degrees M)) fun A => cones M (fun d => M.mem d A)

def coins (I a : M.obj) :=
  cut M (M.power (vectors M I)) fun A => Fair M (fun z => M.mem (vector M I a z) A)

/-- This is Martin outermost, evaluated on the whole internal power set. -/
def outer (I a : M.obj) :=
  cut M (M.power (cross M (degrees M) (vectors M I))) fun A =>
    cones M fun d => Fair M fun z => M.mem (M.ordered d (vector M I a z)) A

def ultra (X U : M.obj) :=
  M.sub U (M.power X) ∧ M.mem X U ∧ ¬ M.mem M.empty U ∧
  (∀ A B, M.mem A U → M.sub A B → M.sub B X → M.mem B U) ∧
  (∀ A B, M.mem A U → M.mem B U → M.mem (cut M A (fun x => M.mem x B)) U) ∧
  ∀ A, M.sub A X → M.mem A U ∨ M.mem (cut M X (fun x => ¬ M.mem x A)) U

def pull (X f B : M.obj) := cut M X fun x => M.mem (read M f x) B

/-- Target first. -/
def RK (Y V X U : M.obj) :=
  ∃ f, Maps M X Y f ∧ ∀ B, M.sub B Y → (M.mem B V ↔ M.mem (pull M X f B) U)

def cancellation (I a J b : M.obj) :=
  RK M (cross M (degrees M) (vectors M J)) (outer M J b)
       (cross M (degrees M) (vectors M I)) (outer M I a) ↔
  RK M (vectors M J) (coins M J b) (vectors M I) (coins M I a)

def rigidity (I a : M.obj) :=
  ∀ U, ultra M (degrees M) U →
    RK M (degrees M) (martin M) (degrees M) U →
    RK M (degrees M) U (cross M (degrees M) (vectors M I)) (outer M I a) →
    U = martin M

/-- Proposition only. The target includes empty lists and arbitrary internal U. -/
def Printed (M : Model.{u}) : Prop :=
  AD M → ∀ I a, lists M I a →
    (∀ J b, lists M J b → cancellation M I a J b) ∧ rigidity M I a

#check (Printed : Model.{u} → Prop)
end IU881
