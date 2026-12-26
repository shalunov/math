import IU622Graph
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
open IU16410
universe u
namespace IU622
variable {M : Sets.{u}} {A : Type u}

/-- Equivalence classes in a given row, with the tag retained separately. -/
def ClassOf (M : Sets) (E C a r B : M.obj) : Prop :=
  ∃ e, M.atPair E a e ∧ ∀ z, M.mem z B ↔ M.mem z C ∧ M.atPair e r z

def Tagged (M : Sets) (E C κ P d : M.obj) : Prop :=
  ∃ a r B, M.mem a κ ∧ M.mem r P ∧ ClassOf M E C a r B ∧ d = M.ordered a B

def Restriction (M : Sets) (E C κ P D : M.obj) : Prop :=
  ∀ d, M.mem d D ↔ Tagged M E C κ P d

def Counted (M : Sets) (w : M.obj) : Prop := ∃ T, TC M w T ∧ M.AtMost T M.omega

inductive Mode where
  | hc
  | tagged

def Hits (M : Sets) (u : Mode) (w y : M.obj) : Prop :=
  match u with
  | .hc => ∃ T, TC M w T ∧ M.mem y T
  | .tagged => ∃ a B, w = M.ordered a B ∧ M.mem y B

/-- These are purely internal objects, including the map family and its
set of finite sequences. No hypothesis of uniform class representatives. -/
structure Data (M : Sets.{u}) (u : Mode) where
  C : M.obj
  κ : M.obj
  E : M.obj
  D : M.obj
  δ : M.obj
  F : M.obj
  dom : M.obj
  cod : M.obj
  rowSpace : M.obj
  maps : M.obj
  cantor : ∀ r, M.mem r C ↔ M.Map r M.omega M.two
  rows : M.Ordinal κ
  relations : M.Map E κ rowSpace
  equivalences : ∀ a, M.mem a κ →
    (∀ x, M.mem x C → M.atPair (M.app E a) x x) ∧
    (∀ x y, M.mem x C → M.mem y C → M.atPair (M.app E a) x y → M.atPair (M.app E a) y x) ∧
    (∀ x y z, M.mem x C → M.mem y C → M.mem z C → M.atPair (M.app E a) x y →
      M.atPair (M.app E a) y z → M.atPair (M.app E a) x z)
  small : ∀ a r B, M.mem a κ → M.mem r C → ClassOf M E C a r B → M.AtMost B M.omega
  tagged : Restriction M E C κ C D
  index : M.Ordinal δ
  finite : ∀ d, M.mem d dom ↔ ∃ n, M.mem n M.omega ∧ M.Map d n D
  family : M.Map F δ maps
  functions : ∀ i, M.mem i δ → M.Map (M.app F i) dom cod
  outputs : ∀ w, M.mem w cod → match u with
    | .hc => Counted M w
    | .tagged => M.mem w D

/-- Positions of the repeated representatives are *internal* naturals. -/
def Realizes (M : Sets) (E C n a t x d : M.obj) : Prop :=
  ∀ j, M.mem j n → ∃ b k r B w,
    M.atPair a j b ∧ M.atPair t j k ∧ M.atPair x k r ∧ ClassOf M E C b r B ∧
      w = M.ordered b B ∧ M.atPair d j w

def Bad (M : Sets) (u : Mode) (E C D F i n a t x y : M.obj) : Prop :=
  ∃ d f w, M.Map d n D ∧ Realizes M E C n a t x d ∧
    M.atPair F i f ∧ M.atPair f d w ∧ Hits M u w y

variable {e : Env M A} {E C κ P d f a t n i x y B r : A → M.obj}
theorem V.cls (Z : ZF M) (hE : V e E) (hC : V e C) (ha : V e a)
    (hr : V e r) (hB : V e B) :
    D e (fun s => ClassOf M (E s) (C s) (a s) (r s) (B s)) := by
  unfold ClassOf
  apply D.ex
  apply D.and (V.atPair Z hE.up ha.up (last e))
  apply D.all
  exact ((last e.up).mem hB.up.up).iff (((last e.up).mem hC.up.up).and
    (V.atPair Z (last e).up hr.up.up (last e.up)))

theorem V.tagged (Z : ZF M) (hE : V e E) (hC : V e C) (hk : V e κ)
    (hp : V e P) (hd : V e d) :
    D e (fun s => Tagged M (E s) (C s) (κ s) (P s) (d s)) := by
  unfold Tagged
  apply D.ex
  apply D.ex
  apply D.ex
  exact ((last e).up.up.mem hk.up.up.up).and
    (((last e.up).up.mem hp.up.up.up).and
      ((V.cls Z hE.up.up.up hC.up.up.up (last e).up.up (last e.up).up (last e.up.up)).and
        (V.ordered Z (last e).up.up (last e.up.up) hd.up.up.up)))

theorem V.hits (Z : ZF M) (u : Mode) (hx : V e x) (hy : V e y) :
    D e (fun s => Hits M u (x s) (y s)) := by
  cases u <;> unfold Hits
  · apply D.ex
    exact (hx.up.tc (last e)).and (hy.up.mem (last e))
  · apply D.ex
    apply D.ex
    exact (V.ordered Z (last e).up (last e.up) hx.up.up).and (hy.up.up.mem (last e.up))

theorem V.realizes (Z : ZF M) (hE : V e E) (hC : V e C) (hn : V e n) (ha : V e a)
    (ht : V e t) (hx : V e x) (hd : V e d) :
    D e (fun s => Realizes M (E s) (C s) (n s) (a s) (t s) (x s) (d s)) := by
  unfold Realizes
  apply D.all
  apply D.imp ((last e).mem hn.up)
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  have j := (last e).up.up.up.up.up
  have b := (last e.up).up.up.up.up
  have k := (last e.up.up).up.up.up
  have q := (last e.up.up.up).up.up
  have L := (last e.up.up.up.up).up
  have w := last e.up.up.up.up.up
  apply D.and (V.atPair Z ha.up.up.up.up.up.up j b)
  apply D.and (V.atPair Z ht.up.up.up.up.up.up j k)
  apply D.and (V.atPair Z hx.up.up.up.up.up.up k q)
  apply D.and (V.cls Z hE.up.up.up.up.up.up hC.up.up.up.up.up.up b q L)
  exact (V.ordered Z b L w).and (V.atPair Z hd.up.up.up.up.up.up j w)

theorem V.bad (Z : ZF M) (u : Mode) (hE : V e E) (hC : V e C) (hD : V e d)
    (hf : V e f) (hi : V e i) (hn : V e n) (ha : V e a) (ht : V e t)
    (hx : V e x) (hy : V e y) :
    D e (fun s => Bad M u (E s) (C s) (d s) (f s) (i s) (n s) (a s) (t s) (x s) (y s)) := by
  unfold Bad
  apply D.ex
  apply D.ex
  apply D.ex
  have p := (last e).up.up
  have g := (last e.up).up
  have w := last e.up.up
  apply D.and (V.map Z p hn.up.up.up hD.up.up.up)
  apply D.and (V.realizes Z hE.up.up.up hC.up.up.up hn.up.up.up ha.up.up.up
    ht.up.up.up hx.up.up.up p)
  apply D.and (V.atPair Z hf.up.up.up hi.up.up.up g)
  exact (V.atPair Z g p w).and (V.hits Z u w hy.up.up.up)

end IU622
