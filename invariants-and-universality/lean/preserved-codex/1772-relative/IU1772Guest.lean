import IU1772Sites
/-! Model-relative graph predicates with actual sets as vertices, edges, colors, finite restrictions, paths and degree witnesses. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)

variable {N : ZFSet.{u}} {A : Type (u+1)} {c : Env N A} (U : Space N)

def Below (N X Y : ZFSet.{u}) : Prop :=
  (∃ f ∈ N, Injects X Y f)

include U in
def Test.Below {X Y : A → ZFSet.{u}}
    (hX : Slot c X) (hY : Slot c Y) :
    Test c (fun w => Below N (X w) (Y w)) :=
  (Test.ex (Test.inj U hX.up hY.up Slot.new))

def EqualSize (N X Y : ZFSet.{u}) : Prop :=
  (∃ f ∈ N, (Injects X Y f ∧ (∀ y ∈ Y, (∃ x ∈ X, pair x y ∈ f))))

include U in
def Test.EqualSize {X Y : A → ZFSet.{u}}
    (hX : Slot c X) (hY : Slot c Y) :
    Test c (fun w => EqualSize N (X w) (Y w)) :=
  (Test.ex (Test.and (Test.inj U hX.up hY.up Slot.new) (Test.every U hY.up (Test.someIn U hX.up.up
    (Test.edge U Slot.new Slot.new.up Slot.new.up.up)))))

def Sub (X Y : ZFSet.{u}) : Prop :=
  (∀ t ∈ X, t ∈ Y)

include U in
def Test.Sub {X Y : A → ZFSet.{u}}
    (hX : Slot c X) (hY : Slot c Y) :
    Test c (fun w => Sub (X w) (Y w)) :=
  (Test.every U hX (Test.mem Slot.new hY.up))

def Nonvoid (X : ZFSet.{u}) : Prop :=
  (∃ t ∈ X, t = t)

include U in
def Test.Nonvoid {X : A → ZFSet.{u}}
    (hX : Slot c X) :
    Test c (fun w => Nonvoid (X w)) :=
  (Test.someIn U hX (Test.eq Slot.new Slot.new))

def Simple (X D : ZFSet.{u}) : Prop :=
  ((∀ e ∈ D, (∃ x ∈ X, (∃ y ∈ X, e = pair x y))) ∧ (∀ x ∈ X, ((¬ pair x x ∈ D) ∧ (∀ y ∈ X, (pair x y ∈ D ↔
    pair y x ∈ D)))))

include U in
def Test.Simple {X D : A → ZFSet.{u}}
    (hX : Slot c X) (hD : Slot c D) :
    Test c (fun w => Simple (X w) (D w)) :=
  (Test.and (Test.every U hD (Test.someIn U hX.up (Test.someIn U hX.up.up (Test.pairIs U Slot.new.up
    Slot.new Slot.new.up.up)))) (Test.every U hX (Test.and (Test.not (Test.edge U Slot.new Slot.new hD.up))
    (Test.every U hX.up (Test.iff (Test.edge U Slot.new.up Slot.new hD.up.up) (Test.edge U Slot.new
    Slot.new.up hD.up.up))))))

def Neighbors (X D x B : ZFSet.{u}) : Prop :=
  (Sub B X ∧ (∀ z ∈ X, (z ∈ B ↔ pair x z ∈ D)))

include U in
def Test.Neighbors {X D x B : A → ZFSet.{u}}
    (hX : Slot c X) (hD : Slot c D) (hx : Slot c x) (hB : Slot c B) :
    Test c (fun w => Neighbors (X w) (D w) (x w) (B w)) :=
  (Test.and (Test.Sub U hB hX) (Test.every U hX (Test.iff (Test.mem Slot.new hB.up) (Test.edge U hx.up
    Slot.new hD.up))))

def Cap (N r X D : ZFSet.{u}) : Prop :=
  (∀ x ∈ X, (∃ B ∈ N, (∃ t ∈ r, (Neighbors X D x B ∧ Below N B t))))

include U in
def Test.Cap {r X D : A → ZFSet.{u}}
    (hr : Slot c r) (hX : Slot c X) (hD : Slot c D) :
    Test c (fun w => Cap N (r w) (X w) (D w)) :=
  (Test.every U hX (Test.ex (Test.someIn U hr.up.up (Test.and (Test.Neighbors U hX.up.up.up hD.up.up.up
    Slot.new.up.up Slot.new.up) (Test.Below U Slot.new.up Slot.new)))))

def Two (X D x y : ZFSet.{u}) : Prop :=
  (x = y ∨ (pair x y ∈ D ∨ (∃ z ∈ X, (pair x z ∈ D ∧ pair z y ∈ D))))

include U in
def Test.Two {X D x y : A → ZFSet.{u}}
    (hX : Slot c X) (hD : Slot c D) (hx : Slot c x) (hy : Slot c y) :
    Test c (fun w => Two (X w) (D w) (x w) (y w)) :=
  (Test.or (Test.eq hx hy) (Test.or (Test.edge U hx hy hD) (Test.someIn U hX (Test.and (Test.edge U hx.up
    Slot.new hD.up) (Test.edge U Slot.new hy.up hD.up)))))

def Three (X D x y : ZFSet.{u}) : Prop :=
  (Two X D x y ∨ (∃ z ∈ X, (∃ w ∈ X, (pair x z ∈ D ∧ (pair z w ∈ D ∧ pair w y ∈ D)))))

include U in
def Test.Three {X D x y : A → ZFSet.{u}}
    (hX : Slot c X) (hD : Slot c D) (hx : Slot c x) (hy : Slot c y) :
    Test c (fun w => Three (X w) (D w) (x w) (y w)) :=
  (Test.or (Test.Two U hX hD hx hy) (Test.someIn U hX (Test.someIn U hX.up (Test.and (Test.edge U hx.up.up
    Slot.new.up hD.up.up) (Test.and (Test.edge U Slot.new.up Slot.new hD.up.up) (Test.edge U Slot.new
    hy.up.up hD.up.up))))))

/-- Bipartite, connected, with diameter exactly three. -/
def Diameter (N X D : ZFSet.{u}) : Prop :=
  ((∃ B ∈ N, (Sub B X ∧ (∀ x ∈ X, (∀ y ∈ X, (pair x y ∈ D → (x ∈ B ↔ (¬ y ∈ B))))))) ∧ ((∀ x ∈ X, (∀ y ∈ X,
    Three X D x y)) ∧ (∃ x ∈ X, (∃ y ∈ X, (¬ Two X D x y)))))

include U in
def Test.Diameter {X D : A → ZFSet.{u}}
    (hX : Slot c X) (hD : Slot c D) :
    Test c (fun w => Diameter N (X w) (D w)) :=
  (Test.and (Test.ex (Test.and (Test.Sub U Slot.new hX.up) (Test.every U hX.up (Test.every U hX.up.up
    (Test.imp (Test.edge U Slot.new.up Slot.new hD.up.up.up) (Test.iff (Test.mem Slot.new.up Slot.new.up.up)
    (Test.not (Test.mem Slot.new Slot.new.up.up)))))))) (Test.and (Test.every U hX (Test.every U hX.up
    (Test.Three U hX.up.up hD.up.up Slot.new.up Slot.new))) (Test.someIn U hX (Test.someIn U hX.up (Test.not
    (Test.Two U hX.up.up hD.up.up Slot.new.up Slot.new))))))

def Step (i j : ZFSet.{u}) : Prop :=
  (i ∈ j ∧ (Sub i j ∧ (∀ t ∈ j, (t ∈ i ∨ t = i))))

include U in
def Test.Step {i j : A → ZFSet.{u}}
    (hi : Slot c i) (hj : Slot c j) :
    Test c (fun w => Step (i w) (j w)) :=
  (Test.and (Test.mem hi hj) (Test.and (Test.Sub U hi hj) (Test.every U hj (Test.or (Test.mem Slot.new
    hi.up) (Test.eq Slot.new hi.up)))))

def Discrete (n : ZFSet.{u}) : Prop :=
  (Nonvoid n → (∃ i ∈ n, Step i n))

include U in
def Test.Discrete {n : A → ZFSet.{u}}
    (hn : Slot c n) :
    Test c (fun w => Discrete (n w)) :=
  (Test.imp (Test.Nonvoid U hn) (Test.someIn U hn (Test.Step U Slot.new hn.up)))

/-- No nonzero limit ordinal at or below n. -/
def FiniteOrdinal (n : ZFSet.{u}) : Prop :=
  (OrdinalSet n ∧ (Discrete n ∧ (∀ i ∈ n, Discrete i)))

include U in
def Test.FiniteOrdinal {n : A → ZFSet.{u}}
    (hn : Slot c n) :
    Test c (fun w => FiniteOrdinal (n w)) :=
  (Test.and (Test.ordinal U hn) (Test.and (Test.Discrete U hn) (Test.every U hn (Test.Discrete U Slot.new))))

/-- Every nonempty finite induced subgraph has a vertex of degree at most one. -/
def Acyclic (N X D : ZFSet.{u}) : Prop :=
  (∀ T ∈ N, (Sub T X → (Nonvoid T → ((∃ n ∈ N, (FiniteOrdinal n ∧ EqualSize N T n)) → (∃ x ∈ T, (∀ y ∈ T, (∀
    z ∈ T, (pair x y ∈ D → (pair x z ∈ D → y = z)))))))))

include U in
def Test.Acyclic {X D : A → ZFSet.{u}}
    (hX : Slot c X) (hD : Slot c D) :
    Test c (fun w => Acyclic N (X w) (D w)) :=
  (Test.all (Test.imp (Test.Sub U Slot.new hX.up) (Test.imp (Test.Nonvoid U Slot.new) (Test.imp (Test.ex
    (Test.and (Test.FiniteOrdinal U Slot.new) (Test.EqualSize U Slot.new.up Slot.new))) (Test.someIn U
    Slot.new (Test.every U Slot.new.up (Test.every U Slot.new.up.up (Test.imp (Test.edge U Slot.new.up.up
    Slot.new.up hD.up.up.up.up) (Test.imp (Test.edge U Slot.new.up.up Slot.new hD.up.up.up.up) (Test.eq
    Slot.new.up Slot.new))))))))))

def EmptySet (i : ZFSet.{u}) : Prop :=
  (¬ Nonvoid i)

include U in
def Test.EmptySet {i : A → ZFSet.{u}}
    (hi : Slot c i) :
    Test c (fun w => EmptySet (i w)) :=
  (Test.not (Test.Nonvoid U hi))

/-- Length at most n, with repetition allowed to pad a shorter walk. -/
def Walk (N X D n x y : ZFSet.{u}) : Prop :=
  (∃ j ∈ N, (∃ f ∈ N, (Step n j ∧ (IsFunc j X f ∧ ((∃ o ∈ j, (EmptySet o ∧ pair o x ∈ f)) ∧ (pair n y ∈ f ∧
    (∀ a ∈ j, (∀ b ∈ j, (Step a b → (∀ s ∈ X, (∀ t ∈ X, (pair a s ∈ f → (pair b t ∈ f → (s = t ∨ pair s t ∈
    D))))))))))))))

include U in
def Test.Walk {X D n x y : A → ZFSet.{u}}
    (hX : Slot c X) (hD : Slot c D) (hn : Slot c n) (hx : Slot c x) (hy : Slot c y) :
    Test c (fun w => Walk N (X w) (D w) (n w) (x w) (y w)) :=
  (Test.ex (Test.ex (Test.and (Test.Step U hn.up.up Slot.new.up) (Test.and (Test.func U Slot.new.up hX.up.up
    Slot.new) (Test.and (Test.someIn U Slot.new.up (Test.and (Test.EmptySet U Slot.new) (Test.edge U
    Slot.new hx.up.up.up Slot.new.up))) (Test.and (Test.edge U hn.up.up hy.up.up Slot.new) (Test.every U
    Slot.new.up (Test.every U Slot.new.up.up (Test.imp (Test.Step U Slot.new.up Slot.new) (Test.every U
    hX.up.up.up.up (Test.every U hX.up.up.up.up.up (Test.imp (Test.edge U Slot.new.up.up.up Slot.new.up
    Slot.new.up.up.up.up) (Test.imp (Test.edge U Slot.new.up.up Slot.new Slot.new.up.up.up.up) (Test.or
    (Test.eq Slot.new.up Slot.new) (Test.edge U Slot.new.up Slot.new hD.up.up.up.up.up.up)))))))))))))))

end MixedBV.Ground.Relative
end
