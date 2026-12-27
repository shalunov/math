import IU873Computable
/-! A record is a word of words. Row r lists the outputs on its initial
segment of inputs. Each recorded call must have all the entries it used.
The opcodes are those of IU823FO.Machine.Row, including unbounded search.
A record can witness a particular output without a global totality test. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


def tag (r x : N M) := look (look r x)
def avail (r j x : N M) := x < lo (look r j)
def preArg (x : N M) := cp (lo x) (pred (hi x))
def recArg (r j x : N M) :=
  cp (lo x) (cp (pred (hi x)) (tag r j (preArg x)))

def unary (r p j x y : N M) :=
  avail r j x ∧
    ((p = S (S 1) ∧ y = S (tag r j x)) ∨
     (p = S (S (S 1)) ∧ y = lo (tag r j x)) ∨
     (p = S (S (S (S 1))) ∧ y = hi (tag r j x)))

def findZero (r j x y : N M) :=
  avail r j (cp x y) ∧ tag r j (cp x y) = 0 ∧
  ∀ z, z < y → avail r j (cp x z) ∧ tag r j (cp x z) ≠ 0

def recurrence (r i j k x y : N M) :=
  (hi x = 0 ∧ avail r j (lo x) ∧ y = tag r j (lo x)) ∨
  (hi x ≠ 0 ∧ preArg x < x ∧ avail r k (recArg r i x) ∧ y = tag r k (recArg r i x))

def binary (r i p j k x y : N M) :=
  (p = S (S (S (S (S (S 1))))) ∧ avail r k x ∧ avail r j (tag r k x) ∧
    y = tag r j (tag r k x)) ∨
  (p = S (S (S (S (S (S (S 1)))))) ∧ avail r j x ∧ avail r k x ∧
    y = cp (tag r j x) (tag r k x)) ∨
  (p = S (S (S (S (S (S (S (S 1))))))) ∧ recurrence r i j k x y)

def select (r j k l x y : N M) :=
  avail r j x ∧ avail r k x ∧ avail r l x ∧
    ((tag r j x = 0 ∧ y = tag r k x) ∨ (tag r j x ≠ 0 ∧ y = tag r l x))

def line (o : Fn M) (r i ins x y : N M) :=
  let p := lo ins
  let u := hi ins
  (p = 0 ∧ y = o x) ∨ (p = 1 ∧ y = x) ∨ (p = S 1 ∧ y = u) ∨
  (u < i ∧ unary r p u x y) ∨
  (p = S (S (S (S (S 1)))) ∧ u < i ∧ findZero r u x y) ∨
  (lo u < i ∧ hi u < i ∧ binary r i p (lo u) (hi u) x y) ∨
  (p = S (S (S (S (S (S (S (S (S 1)))))))) ∧ lo u < i ∧ lo (hi u) < i ∧ hi (hi u) < i ∧
    select r (lo u) (lo (hi u)) (hi (hi u)) x y)

def Valid (o : Fn M) (p r n : N M) :=
  ∀ i, i < n → ∀ x, x < lo (look r i) → line o r i (look p i) x (tag r i x)

/-- The search parameter is the low field of w. The high field holds
a finite certificate for a zero of the indicated output register. -/
def Witness (o : Fn M) (q w : N M) :=
  let p := lo (lo q)
  let k := hi (lo q)
  let r := hi w
  let x := cp (hi q) (lo w)
  k < lo p ∧ Valid o p r (lo p) ∧ avail r k x ∧ tag r k x = 0

syntax "chk873" : tactic
macro_rules
  | `(tactic| chk873) => `(tactic| repeat' first
    | with_reducible apply Check.and | with_reducible apply Check.or
    | with_reducible apply Check.ne | with_reducible apply Check.eq
    | with_reducible apply Check.lt | with_reducible apply Check.le
    | with_reducible apply Check.all | assumption
    | with_reducible apply Computes.kon | with_reducible apply Computes.ident
    | with_reducible apply Computes.left | with_reducible apply Computes.right
    | with_reducible apply Computes.pair | with_reducible apply Computes.prev
    | with_reducible apply Computes.succ | with_reducible apply Computes.look)

theorem check_find (u : Computes o a) (h : Computes o b) (v : Computes o c)
    (w : Computes o d) : Check o (fun z => findZero (a z) (b z) (c z) (d z)) := by
  let r := u.ap Computes.ident.left
  let j := h.ap Computes.ident.left
  let x := v.ap Computes.ident.left
  unfold findZero avail tag
  chk873

theorem check_binary (u : Computes o a) (h : Computes o b) (v : Computes o c)
    (w : Computes o d) (l : Computes o e) (s : Computes o f) (m : Computes o g) :
    Check o (fun z => binary (a z) (b z) (c z) (d z) (e z) (f z) (g z)) := by
  unfold binary recurrence recArg preArg avail tag
  chk873

theorem check_line (ho : Inside o) (u : Computes o a) (h : Computes o b) (v : Computes o c)
    (w : Computes o d) (l : Computes o e) :
    Check o (fun z => line o (a z) (b z) (c z) (d z) (e z)) := by
  have read := (Computes.self ho).ap w
  have find := check_find u v.right w l
  have bin := check_binary u h v.left v.right.left v.right.right w l
  unfold line
  dsimp only
  unfold unary select avail tag
  chk873

theorem check_valid (ho : Inside o) (u : Computes o a) (h : Computes o b) (v : Computes o c) :
    Check o (fun z => Valid o (a z) (b z) (c z)) := by
  let r := h.ap Computes.ident.left.left
  let p := u.ap Computes.ident.left.left
  let j := h.ap Computes.ident.left
  unfold Valid tag
  apply Check.all v
  apply Check.all (j.look Computes.ident.right).left
  exact check_line ho r Computes.ident.left.right (p.look Computes.ident.left.right)
    Computes.ident.right ((r.look Computes.ident.left.right).look Computes.ident.right)

theorem check_witness (ho : Inside o) (u : Computes o a) (v : Computes o b) :
    Check o (fun z => Witness o (a z) (b z)) := by
  have t := check_valid ho u.left.left v.right u.left.left.left
  unfold Witness avail tag
  dsimp only
  chk873

end IU873.Machine
