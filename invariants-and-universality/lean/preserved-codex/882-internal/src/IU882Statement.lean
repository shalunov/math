import IU823WordsFO

open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-- The set builder only returns a set if it exists uniquely. All uses below
are justified by ZF separation or replacement in the same structure. -/
def collect (M : Model.{u}) (p : M.obj → Prop) :=
  pick M.empty fun a => ∀ x, M.mem x a ↔ p x

def C (M : Model.{u}) := M.power M.omega
def Deg (M : Model.{u}) := collect M fun d => ∃ x : Real M, d = degree x
def E0 (x y : Real M) := ∃ n : N M, ∀ i, n ≤ i → bit x i = bit y i
def cls (x : Real M) := collect M fun z => ∃ y : Real M, z = y.v ∧ E0 x y
def Q (M : Model.{u}) := collect M fun q => ∃ x : Real M, q = cls x

/-- Graph with exactly the specified domain. The unconstrained Sets.app
operation is deliberately never used. -/
def GraphOn (M : Model.{u}) (X g : M.obj) (f : M.obj → M.obj) :=
  ∀ z, M.mem z g ↔ ∃ x, M.mem x X ∧ z = M.ordered x (f x)
def Maps (M : Model.{u}) (X Y g : M.obj) :=
  GraphOn M X g (read M g) ∧ ∀ x, M.mem x X → M.mem (read M g x) Y
def inj (M : Model.{u}) (X g : M.obj) :=
  ∀ x y, M.mem x X → M.mem y X → read M g x = read M g y → x = y
def inv (M : Model.{u}) (X g A : M.obj) :=
  collect M fun x => M.mem x X ∧ M.mem (read M g x) A
def Ultra (M : Model.{u}) (X U : M.obj) :=
  (∀ A, M.mem A U → M.sub A X) ∧ M.mem X U ∧ ¬ M.mem M.empty U ∧
  (∀ A B T, M.mem A U → M.mem B U → M.sub T X →
    (∀ x, M.mem x A → M.mem x B → M.mem x T) → M.mem T U) ∧
  ∀ A, M.sub A X → M.mem A U ∨ ∃ B, M.mem B U ∧ ∀ x, M.mem x B → ¬ M.mem x A

/-- Source X,U to target Y,V. Every map and every tested subset is internal. -/
def Projects (M : Model.{u}) (X U Y V : M.obj) :=
  ∃ g, Maps M X Y g ∧ ∀ A, M.sub A Y → (M.mem A V ↔ M.mem (inv M X g A) U)
def Strict (M : Model.{u}) (X U Y V : M.obj) :=
  Ultra M Y V ∧ Projects M X U Y V ∧ ¬ Projects M Y V X U

/-- A basis element is coded by a finite internal word. -/
def Cylinder (w : N M) (x : Real M) :=
  ∀ i, i < lo w → bit x i = bool (look w i)
def Comeager (M : Model.{u}) (p : Real M → Prop) :=
  ∃ O : Real M,
    (∀ n k : N M, ∀ x : Real M, ∃ y : Real M,
      (∀ i, i < k → bit x i = bit y i) ∧
      ∃ w, M.mem (cp n w).v O.v ∧ Cylinder w y) ∧
    ∀ x : Real M, (∀ n : N M, ∃ w, M.mem (cp n w).v O.v ∧ Cylinder w x) → p x

/-- Open cover with mass at most 2^(-n). At each depth k, inject the
covered k-strings times all n-strings into the set of k-strings.
A binary string of length k is represented by a subset of k. -/
def Budget (O : Real M) (n : N M) :=
  ∀ k : N M, ∃ g,
    (∀ s t, M.sub s k.v → M.sub t n.v →
      (∃ w, M.mem w.v O.v ∧ lo w ≤ k ∧ Cylinder w (view M s)) →
      M.sub (read M g (M.ordered s t)) k.v) ∧
    ∀ s t r u, M.sub s k.v → M.sub t n.v → M.sub r k.v → M.sub u n.v →
      (∃ w, M.mem w.v O.v ∧ lo w ≤ k ∧ Cylinder w (view M s)) →
      (∃ w, M.mem w.v O.v ∧ lo w ≤ k ∧ Cylinder w (view M r)) →
      read M g (M.ordered s t) = read M g (M.ordered r u) → s = r ∧ t = u
def Conull (M : Model.{u}) (p : Real M → Prop) :=
  ∀ n : N M, ∃ O : Real M, Budget O n ∧
    ∀ x : Real M, ¬ p x → ∃ w : N M, M.mem w.v O.v ∧ Cylinder w x

def Martin (M : Model.{u}) (U : M.obj) :=
  ∀ A, M.sub A (Deg M) →
    (M.mem A U ↔ ∃ b : Real M, ∀ x, TLe b x → M.mem (degree x) A)
def Cat (a : Real M) (U : M.obj) :=
  ∀ A, M.sub A (Deg M) →
    (M.mem A U ↔ Comeager M fun z => M.mem (degree (join a z)) A)

def Initial (M : Model.{u}) (I : M.obj) := I = M.omega ∨ M.mem I M.omega
def Arrays (M : Model.{u}) (I : M.obj) := collect M fun g => Maps M I (Deg M) g
def row (z : Real M) (i : N M) := tape fun j => bit z (cp i j)
def output (I b : M.obj) (z : Real M) :=
  collect M fun t => ∃ i, M.mem i I ∧
    t = M.ordered i (degree (join (view M (read M b i)) (row z (asN M i))))
/-- The product uses disjoint rows of a single fair coin real, including
for I = omega. The empty list has a single empty graph as output. -/
def ProductLaw (M : Model.{u}) (I b U : M.obj) :=
  ∀ A, M.sub A (Arrays M I) →
    (M.mem A U ↔ Conull M fun z => M.mem (output I b z) A)

/-- The single common upper bound of §8.8.2. -/
def Common (M : Model.{u}) :=
  ∃ U, Ultra M (Deg M) U ∧
    (∃ W, Martin M W ∧ Strict M (Deg M) U (Deg M) W) ∧
    (∀ a : Real M, ∃ W, Cat a W ∧ Strict M (Deg M) U (Deg M) W) ∧
    (∀ I b, Initial M I → Maps M I (C M) b →
      ∃ W, ProductLaw M I b W ∧ Strict M (Deg M) U (Arrays M I) W)

def Statement := ∀ M : Model.{u}, AD M → Common M
#check (Statement.{u} : Prop)
end IU882
