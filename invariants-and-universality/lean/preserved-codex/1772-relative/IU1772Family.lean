import IU1772Guest
/-! All five systems of hosts and guests, and the minimum over actual set-indexed families. -/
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

def BoundedGraph (N r X D : ZFSet.{u}) : Prop :=
  (Simple X D ∧ Below N X r)

include U in
def Test.BoundedGraph {r X D : A → ZFSet.{u}}
    (hr : Slot c r) (hX : Slot c X) (hD : Slot c D) :
    Test c (fun w => BoundedGraph N (r w) (X w) (D w)) :=
  (Test.and (Test.Simple U hX hD) (Test.Below U hX hr))

def LowGraph (N r X D : ZFSet.{u}) : Prop :=
  (BoundedGraph N r X D ∧ Cap N r X D)

include U in
def Test.LowGraph {r X D : A → ZFSet.{u}}
    (hr : Slot c r) (hX : Slot c X) (hD : Slot c D) :
    Test c (fun w => LowGraph N (r w) (X w) (D w)) :=
  (Test.and (Test.BoundedGraph U hr hX hD) (Test.Cap U hr hX hD))

def BipGuest (N r X D : ZFSet.{u}) : Prop :=
  (Simple X D ∧ (EqualSize N X r ∧ (Cap N r X D ∧ Diameter N X D)))

include U in
def Test.BipGuest {r X D : A → ZFSet.{u}}
    (hr : Slot c r) (hX : Slot c X) (hD : Slot c D) :
    Test c (fun w => BipGuest N (r w) (X w) (D w)) :=
  (Test.and (Test.Simple U hX hD) (Test.and (Test.EqualSize U hX hr) (Test.and (Test.Cap U hr hX hD)
    (Test.Diameter U hX hD))))

def ForestGraph (N r X D : ZFSet.{u}) : Prop :=
  (LowGraph N r X D ∧ Acyclic N X D)

include U in
def Test.ForestGraph {r X D : A → ZFSet.{u}}
    (hr : Slot c r) (hX : Slot c X) (hD : Slot c D) :
    Test c (fun w => ForestGraph N (r w) (X w) (D w)) :=
  (Test.and (Test.LowGraph U hr hX hD) (Test.Acyclic U hX hD))

def Induced (_N X D Y H E : ZFSet.{u}) : Prop :=
  (Injects X Y E ∧ (∀ x ∈ X, (∀ z ∈ X, (∀ y ∈ Y, (∀ t ∈ Y, (pair x y ∈ E → (pair z t ∈ E → (pair x z ∈ D ↔
    pair y t ∈ H))))))))

include U in
def Test.Induced {X D Y H E : A → ZFSet.{u}}
    (hX : Slot c X) (hD : Slot c D) (hY : Slot c Y) (hH : Slot c H) (hE : Slot c E) :
    Test c (fun w => Induced N (X w) (D w) (Y w) (H w) (E w)) :=
  (Test.and (Test.inj U hX hY hE) (Test.every U hX (Test.every U hX.up (Test.every U hY.up.up (Test.every U
    hY.up.up.up (Test.imp (Test.edge U Slot.new.up.up.up Slot.new.up hE.up.up.up.up) (Test.imp (Test.edge U
    Slot.new.up.up Slot.new hE.up.up.up.up) (Test.iff (Test.edge U Slot.new.up.up.up Slot.new.up.up
    hD.up.up.up.up) (Test.edge U Slot.new.up Slot.new hH.up.up.up.up)))))))))

/-- An induced embedding already injects each neighbor set forwards. The extra injection is in the reverse direction. -/
def SameDegree (N X D Y H E : ZFSet.{u}) : Prop :=
  (Induced N X D Y H E ∧ (∀ x ∈ X, (∀ y ∈ Y, (pair x y ∈ E → (∃ B ∈ N, (∃ C ∈ N, (Neighbors X D x B ∧
    (Neighbors Y H y C ∧ Below N C B))))))))

include U in
def Test.SameDegree {X D Y H E : A → ZFSet.{u}}
    (hX : Slot c X) (hD : Slot c D) (hY : Slot c Y) (hH : Slot c H) (hE : Slot c E) :
    Test c (fun w => SameDegree N (X w) (D w) (Y w) (H w) (E w)) :=
  (Test.and (Test.Induced U hX hD hY hH hE) (Test.every U hX (Test.every U hY.up (Test.imp (Test.edge U
    Slot.new.up Slot.new hE.up.up) (Test.ex (Test.ex (Test.and (Test.Neighbors U hX.up.up.up.up
    hD.up.up.up.up Slot.new.up.up.up Slot.new.up) (Test.and (Test.Neighbors U hY.up.up.up.up hH.up.up.up.up
    Slot.new.up.up Slot.new) (Test.Below U Slot.new Slot.new.up)))))))))

def Isometric (N X D Y H E : ZFSet.{u}) : Prop :=
  (SameDegree N X D Y H E ∧ (∀ x ∈ X, (∀ z ∈ X, (∀ y ∈ Y, (∀ t ∈ Y, (∀ n ∈ N, (pair x y ∈ E → (pair z t ∈ E
    → (FiniteOrdinal n → (Walk N X D n x z ↔ Walk N Y H n y t))))))))))

include U in
def Test.Isometric {X D Y H E : A → ZFSet.{u}}
    (hX : Slot c X) (hD : Slot c D) (hY : Slot c Y) (hH : Slot c H) (hE : Slot c E) :
    Test c (fun w => Isometric N (X w) (D w) (Y w) (H w) (E w)) :=
  (Test.and (Test.SameDegree U hX hD hY hH hE) (Test.every U hX (Test.every U hX.up (Test.every U hY.up.up
    (Test.every U hY.up.up.up (Test.all (Test.imp (Test.edge U Slot.new.up.up.up.up Slot.new.up.up
    hE.up.up.up.up.up) (Test.imp (Test.edge U Slot.new.up.up.up Slot.new.up hE.up.up.up.up.up) (Test.imp
    (Test.FiniteOrdinal U Slot.new) (Test.iff (Test.Walk U hX.up.up.up.up.up hD.up.up.up.up.up Slot.new
    Slot.new.up.up.up.up Slot.new.up.up.up) (Test.Walk U hY.up.up.up.up.up hH.up.up.up.up.up Slot.new
    Slot.new.up.up Slot.new.up)))))))))))

inductive Kind where
  | unrestricted | ordinary | bipartite | valency | forest

def Host (N : ZFSet.{u}) (k : Kind) (r X D : ZFSet.{u}) : Prop :=
  match k with
  | .unrestricted => BoundedGraph N r X D
  | .ordinary => LowGraph N r X D
  | .bipartite => BoundedGraph N r X D
  | .valency => LowGraph N r X D
  | .forest => ForestGraph N r X D

include U in
def Test.Host (k : Kind) {r X D : A → ZFSet.{u}}
    (hr : Slot c r) (hX : Slot c X) (hD : Slot c D) :
    Test c (fun w => Host N k (r w) (X w) (D w)) := by
  cases k
  · exact (Test.BoundedGraph U hr hX hD)
  · exact (Test.LowGraph U hr hX hD)
  · exact (Test.BoundedGraph U hr hX hD)
  · exact (Test.LowGraph U hr hX hD)
  · exact (Test.ForestGraph U hr hX hD)

def Guest (N : ZFSet.{u}) (k : Kind) (r X D : ZFSet.{u}) : Prop :=
  match k with
  | .unrestricted => BoundedGraph N r X D
  | .ordinary => LowGraph N r X D
  | .bipartite => BipGuest N r X D
  | .valency => LowGraph N r X D
  | .forest => ForestGraph N r X D

include U in
def Test.Guest (k : Kind) {r X D : A → ZFSet.{u}}
    (hr : Slot c r) (hX : Slot c X) (hD : Slot c D) :
    Test c (fun w => Guest N k (r w) (X w) (D w)) := by
  cases k
  · exact (Test.BoundedGraph U hr hX hD)
  · exact (Test.LowGraph U hr hX hD)
  · exact (Test.BipGuest U hr hX hD)
  · exact (Test.LowGraph U hr hX hD)
  · exact (Test.ForestGraph U hr hX hD)

def Embedding (N : ZFSet.{u}) (k : Kind) (X D Y H E : ZFSet.{u}) : Prop :=
  match k with
  | .unrestricted => Induced N X D Y H E
  | .ordinary => Induced N X D Y H E
  | .bipartite => SameDegree N X D Y H E
  | .valency => SameDegree N X D Y H E
  | .forest => Isometric N X D Y H E

include U in
def Test.Embedding (k : Kind) {X D Y H E : A → ZFSet.{u}}
    (hX : Slot c X) (hD : Slot c D) (hY : Slot c Y) (hH : Slot c H) (hE : Slot c E) :
    Test c (fun w => Embedding N k (X w) (D w) (Y w) (H w) (E w)) := by
  cases k
  · exact (Test.Induced U hX hD hY hH hE)
  · exact (Test.Induced U hX hD hY hH hE)
  · exact (Test.SameDegree U hX hD hY hH hE)
  · exact (Test.SameDegree U hX hD hY hH hE)
  · exact (Test.Isometric U hX hD hY hH hE)

def At (N F i X D : ZFSet.{u}) : Prop :=
  (∃ g ∈ N, (g = pair X D ∧ pair i g ∈ F))

include U in
def Test.At {F i X D : A → ZFSet.{u}}
    (hF : Slot c F) (hi : Slot c i) (hX : Slot c X) (hD : Slot c D) :
    Test c (fun w => At N (F w) (i w) (X w) (D w)) :=
  (Test.ex (Test.and (Test.pairIs U hX.up hD.up Slot.new) (Test.edge U hi.up Slot.new hF.up)))

def Hosts (N : ZFSet.{u}) (k : Kind) (r I F : ZFSet.{u}) : Prop :=
  ((∃ C ∈ N, IsFunc I C F) ∧ (∀ i ∈ I, (∃ X ∈ N, (∃ D ∈ N, (At N F i X D ∧ Host N k r X D)))))

include U in
def Test.Hosts (k : Kind) {r I F : A → ZFSet.{u}}
    (hr : Slot c r) (hI : Slot c I) (hF : Slot c F) :
    Test c (fun w => Hosts N k (r w) (I w) (F w)) :=
  (Test.and (Test.ex (Test.func U hI.up Slot.new hF.up)) (Test.every U hI (Test.ex (Test.ex (Test.and
    (Test.At U hF.up.up.up Slot.new.up.up Slot.new.up Slot.new) (Test.Host U k hr.up.up.up Slot.new.up
    Slot.new))))))

def Answered (N : ZFSet.{u}) (k : Kind) (I F X D : ZFSet.{u}) : Prop :=
  (∃ i ∈ I, (∃ Y ∈ N, (∃ H ∈ N, (∃ E ∈ N, (At N F i Y H ∧ Embedding N k X D Y H E)))))

include U in
def Test.Answered (k : Kind) {I F X D : A → ZFSet.{u}}
    (hI : Slot c I) (hF : Slot c F) (hX : Slot c X) (hD : Slot c D) :
    Test c (fun w => Answered N k (I w) (F w) (X w) (D w)) :=
  (Test.someIn U hI (Test.ex (Test.ex (Test.ex (Test.and (Test.At U hF.up.up.up.up Slot.new.up.up.up
    Slot.new.up.up Slot.new.up) (Test.Embedding U k hX.up.up.up.up hD.up.up.up.up Slot.new.up.up Slot.new.up
    Slot.new))))))

def Covers (N : ZFSet.{u}) (k : Kind) (r I F : ZFSet.{u}) : Prop :=
  (Hosts N k r I F ∧ (∀ X ∈ N, (∀ D ∈ N, (Guest N k r X D → Answered N k I F X D))))

include U in
def Test.Covers (k : Kind) {r I F : A → ZFSet.{u}}
    (hr : Slot c r) (hI : Slot c I) (hF : Slot c F) :
    Test c (fun w => Covers N k (r w) (I w) (F w)) :=
  (Test.and (Test.Hosts U k hr hI hF) (Test.all (Test.all (Test.imp (Test.Guest U k hr.up.up Slot.new.up
    Slot.new) (Test.Answered U k hI.up.up hF.up.up Slot.new.up Slot.new)))))

def Minimum (N : ZFSet.{u}) (k : Kind) (r t : ZFSet.{u}) : Prop :=
  ((∃ I ∈ N, (∃ F ∈ N, (EqualSize N I t ∧ Covers N k r I F))) ∧ (∀ I ∈ N, (∀ F ∈ N, (Covers N k r I F → Below N t I))))

include U in
def Test.Minimum (k : Kind) {r t : A → ZFSet.{u}}
    (hr : Slot c r) (ht : Slot c t) :
    Test c (fun w => Minimum N k (r w) (t w)) :=
  (Test.and (Test.ex (Test.ex (Test.and (Test.EqualSize U Slot.new.up ht.up.up) (Test.Covers U k hr.up.up
    Slot.new.up Slot.new)))) (Test.all (Test.all (Test.imp (Test.Covers U k hr.up.up Slot.new.up Slot.new)
    (Test.Below U ht.up.up Slot.new.up)))))

end MixedBV.Ground.Relative
end
