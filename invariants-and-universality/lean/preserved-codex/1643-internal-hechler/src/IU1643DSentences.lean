import IU1643DSpectrum

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

open IUActualGroundForcing.Membership
local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => IUActualGroundForcing.Membership.both
local infixr:25 " ⟹ₘ " => implies
local notation "AllV" => IUActualGroundForcing.Membership.A

def arrow (x y f : Tm) : Fm :=
  (Ab f fun z => Eb x fun a => Eb y fun b => z ≐ₘ pack a b) ∧ₘ
  Ab x fun a => Eb y fun b => pack a b ∊ₘ f ∧ₘ
    Ab y fun c => pack a c ∊ₘ f ⟹ₘ c ≐ₘ b

def substitution (r c k d t : Tm) : Fm :=
  E fun a => E fun b =>
    arrow r k a ∧ₘ arrow c k b ∧ₘ
    Ab r fun i => Ab c fun j => Ab k fun u => Ab k fun v => Ab k fun z =>
      pack i u ∊ₘ a ⟹ₘ pack j v ∊ₘ b ⟹ₘ pack (pack i j) z ∊ₘ t ⟹ₘ pack (pack u v) z ∊ₘ d

def oneHost (r c k grid square : Tm) : Fm :=
  E fun d => arrow square k d ∧ₘ
    AllV fun t => arrow grid k t ⟹ₘ substitution r c k d t

def family (k square j f : Tm) : Fm :=
  (Ab f fun z => Eb j fun i => E fun d => z ≐ₘ pack i d) ∧ₘ
  Ab j fun i => E fun d => pack i d ∊ₘ f ∧ₘ arrow square k d ∧ₘ
    AllV fun e => pack i e ∊ₘ f ⟹ₘ e ≐ₘ d

def cover (r c k grid square j f : Tm) : Fm :=
  family k square j f ∧ₘ
    AllV fun t => arrow grid k t ⟹ₘ Eb j fun i => E fun d =>
      pack i d ∊ₘ f ∧ₘ substitution r c k d t

def embeds (q j : Tm) : Fm :=
  E fun f => arrow q j f ∧ₘ
    Ab q fun x => Ab q fun y => Ab j fun z =>
      pack x z ∊ₘ f ⟹ₘ pack y z ∊ₘ f ⟹ₘ x ≐ₘ y

def least (r c k grid square q : Tm) : Fm :=
  (E fun f => cover r c k grid square q f) ∧ₘ
    AllV fun j => AllV fun f => cover r c k grid square j f ⟹ₘ embeds q j

/-- Six parameters in outside-to-inside order are the rows, columns,
colors, guest product, host product and proposed index set. -/
def hostFormula := oneHost (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) 6
def minimumFormula := least (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) (bound 5) 6
def testFormula := arrow (bound 3) (bound 2) (bound 5) 6
def parameters (s : Axes) (q : V) := [q,s.square,s.input,s.B,s.C,s.R]

set_option maxRecDepth 4096 in
theorem scope_ok : hostFormula.Scoped 6 = true ∧ minimumFormula.Scoped 6 = true ∧
    testFormula.Scoped 6 = true := by decide

set_option maxHeartbeats 2000000 in
theorem host_eval (W : V) (s : Axes) (q : V) :
    hostFormula.eval W (parameters s q) ↔ Single (some W) s := Iff.rfl

set_option maxHeartbeats 2000000 in
theorem minimum_eval (W : V) (s : Axes) (q : V) :
    minimumFormula.eval W (parameters s q) ↔ Minimum (some W) s q := Iff.rfl

theorem test_eval (W : V) (s : Axes) (q : V) :
    testFormula.eval W (parameters s q) ↔ BMap s.input s.B q := Iff.rfl

set_option maxHeartbeats 2000000 in
theorem host_ambient (s : Axes) (q : V) :
    ambient (parameters s q) hostFormula ↔ Single none s := Iff.rfl

set_option maxHeartbeats 2000000 in
theorem minimum_ambient (s : Axes) (q : V) :
    ambient (parameters s q) minimumFormula ↔ Minimum none s q := Iff.rfl

theorem test_ambient (s : Axes) (q : V) :
    ambient (parameters s q) testFormula ↔ BMap s.input s.B q := Iff.rfl

end
end InvariantsUniversality.FixedMoving.Decoder
