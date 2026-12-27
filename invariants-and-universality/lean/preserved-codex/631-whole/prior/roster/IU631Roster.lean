import IU631Native
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

/-- Each address is (row, input label). The three positions stay ordered. -/
def chart (i j k : N M) := cp i (cp j k)
def fst (p : N M) := lo p
def snd (p : N M) := lo (hi p)
def thd (p : N M) := hi (hi p)
def Used (p j : N M) := j = fst p ∨ j = snd p ∨ j = thd p
def Slot (j : N M) := j = cp (lo j) (hi j) ∧ (hi j = 0 ∨ hi j = 1)
def Mixed (i j k : N M) := ¬(i = j ∧ i = k)
def Chart (p : N M) :=
  p = chart (fst p) (snd p) (thd p) ∧
  Mixed (lo (fst p)) (lo (snd p)) (lo (thd p)) ∧
  ∀ s, Used p s → Slot s ∧ Used p (cp (lo s) 0)
def Doubled (p r : N M) := Used p (cp r 0) ∧ Used p (cp r 1)

def Fits (M : Model.{u}) (κ b : M.obj) (p : N M) (a c d : M.obj) :=
  Chart p ∧ M.mem a κ ∧ M.mem c κ ∧ M.mem d κ ∧
  lo (fst p) = asN M (read M b a) ∧ lo (snd p) = asN M (read M b c) ∧
  lo (thd p) = asN M (read M b d)

def Split (p : N M) (x : Real M) :=
  ∀ r, Doubled p r → ¬ Tail (col x (cp r 0)) (col x (cp r 1))

def Diff (M : Model.{u}) (a b : M.obj) (x y : Real M) := a ≠ b ∨ ¬ Tail x y

def Valid (M : Model.{u}) (p : N M) (a c d : M.obj) (x : Real M) :=
  Split p x ∧ Diff M a c (col x (fst p)) (col x (snd p)) ∧
  Diff M a d (col x (fst p)) (col x (thd p)) ∧
  Diff M c d (col x (snd p)) (col x (thd p))

def triple (M : Model.{u}) (a b c : M.obj) :=
  M.sUnion (M.pair (M.pair a a) (M.pair b c))

theorem tripleMem (M : Model.{u}) (a b c t : M.obj) :
    M.mem t (triple M a b c) ↔ t = a ∨ t = b ∨ t = c := by
  unfold triple
  rw [M.union_spec]
  simp only [M.pair_spec]
  constructor
  · rintro ⟨q,rfl|rfl,hq⟩ <;> simp_all [M.pair_spec]
  · rintro (k|k)
    · exact ⟨_,Or.inl rfl,(M.pair_spec _ _ _).mpr (.inl k)⟩
    · exact ⟨_,Or.inr rfl,(M.pair_spec _ _ _).mpr k⟩

def ord3 (M : Model.{u}) (a b c : M.obj) :=
  triple M (M.ordered (0 : N M).v a) (M.ordered (1 : N M).v b) (M.ordered (S (1 : N M)).v c)

def entry (M : Model.{u}) (x : Real M) (i : N M) (a : M.obj) :=
  M.ordered (cls (col x i)) a

def input (M : Model.{u}) (p : N M) (a c d : M.obj) (x : Real M) :=
  ord3 M (entry M x (fst p) a) (entry M x (snd p) c) (entry M x (thd p) d)

def Fiber (M : Model.{u}) (κ b w : M.obj) (p : N M) (a c d : M.obj) (z x : Real M) :=
  Fits M κ b p a c d ∧ Valid M p a c d x ∧
    ∃ y, M.mem y κ ∧ M.mem (M.ordered (input M p a c d x) (M.ordered (cls z) y)) w

def Functional (M : Model.{u}) (w : M.obj) :=
  ∀ i y z, M.mem (M.ordered i y) w → M.mem (M.ordered i z) w → y = z

theorem usedD (hi : Num A i) (hj : Num A j) : D A (fun t => Used (i t) (j t)) := by
  unfold Used fst snd thd
  roster

theorem chartD (hi : Num A i) : D A (fun t => Chart (i t)) := by
  unfold Chart chart Mixed Slot Used fst snd thd
  roster

theorem fitsD {κ : Γ → M.obj} (hκ : V A κ) (hb : V A b) (hi : Num A i)
    (ha : V A a) (hc : V A c) (hd : V A d) :
    D A (fun t => Fits M (κ t) (b t) (i t) (a t) (c t) (d t)) := by
  unfold Fits fst snd thd
  apply (chartD hi).and
  roster

theorem splitD (hi : Num A i) (hx : RV A x) : D A (fun t => Split (i t) (x t)) := by
  unfold Split Doubled
  repeat' first | with_reducible apply usedD | roster1
  all_goals exact hx.up

theorem validD (hi : Num A i) (ha : V A a) (hc : V A c) (hd : V A d) (hx : RV A x) :
    D A (fun t => Valid M (i t) (a t) (c t) (d t) (x t)) := by
  apply (splitD hi hx).and
  unfold Diff fst snd thd
  roster

theorem inputV (hi : Num A i) (ha : V A a) (hc : V A c) (hd : V A d) (hx : RV A x) :
    V A (fun t => input M (i t) (a t) (c t) (d t) (x t)) := by
  unfold input ord3 triple entry fst snd thd
  roster

theorem fiberD {κ w : Γ → M.obj} (hκ : V A κ) (hb : V A b) (hw : V A w) (hi : Num A i)
    (ha : V A a) (hc : V A c) (hd : V A d) (hz : RV A z) (hx : RV A x) :
    D A (fun t => Fiber M (κ t) (b t) (w t) (i t) (a t) (c t) (d t) (z t) (x t)) := by
  apply (fitsD hκ hb hi ha hc hd).and
  apply (validD hi ha hc hd hx).and
  apply D.ex
  exact ((V.last _).mem hκ.up).and
    (((inputV hi ha hc hd hx).up.ord ((clsV hz).up.ord (V.last _))).mem hw.up)

theorem fiberUnique {κ b w a c d : M.obj} {p : N M} {x z u : Real M}
    (hw : Functional M w) (t : Fiber M κ b w p a c d z x) (v : Fiber M κ b w p a c d u x) :
    cls z = cls u := by
  obtain ⟨_,_,_,_,h⟩ := t
  obtain ⟨_,_,_,_,g⟩ := v
  exact (op_inj (M:=M) (hw _ _ _ h g)).1

end IU631FO
