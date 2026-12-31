import CohenInternal.History
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

def length (a x : M.obj) := minim (M:=M) (fun n => ∃ T, Walk a x n T)
def cuts (a x : M.obj) := pick M.empty (fun T => ∃ n : N M, Walk a x n T)
def label (a x : M.obj) (i : N M) :=
  Fair (M:=M) a (cut (cuts (M:=M) a x) (S i))

theorem lengthD (a : V C F) (x : V C H₀) :
    Num C (fun v => length (M:=M) (F v) (H₀ v)) := by
  apply minD
  apply D.ex
  exact walkD a.up.up x.up.up (Num.norm (V.last C)).up (V.last C.up)

theorem cutsD (a : V C F) (x : V C H₀) :
    V C (fun v => cuts (M:=M) (F v) (H₀ v)) := by
  apply V.pick (r:=fun v T => ∃ n : N M, Walk (F v) (H₀ v) n T) (V.const _)
  apply D.exN
  exact walkD a.up.up x.up.up (Num.norm (V.last C.up)) (V.last C).up

theorem labelD (a : V C F) (x : V C H₀) (i : Num C I) :
    D C (fun v => label (M:=M) (F v) (H₀ v) (I v)) :=
  fairD a (cutD (cutsD a x) i.s)

theorem length_eq (p : Walk a₀ x₀ n T) : length (M:=M) a₀ x₀ = n := by
  have d : LocalPred M (fun m => ∃ U, Walk a₀ x₀ m U) := by
    intro Γ C I h
    apply D.ex
    exact walkD (V.const _) (V.const _) h.up (V.last C)
  obtain ⟨⟨_,q⟩,_⟩ := min_spec (P:=fun m => ∃ U, Walk a₀ x₀ m U) d ⟨n,T,p⟩
  exact (walk_unique q p).1

theorem cuts_eq (p : Walk a₀ x₀ n T) : cuts (M:=M) a₀ x₀ = T :=
  pick_spec (p:=fun U => ∃ m : N M, Walk a₀ x₀ m U) ⟨_,p⟩
    (fun _ ⟨_,q⟩ => (walk_unique q p).2)

def WordSet (a x L : M.obj) :=
  ∀ z, M.mem z L ↔ M.mem z (length (M:=M) a x).v ∧ label a x (asN M z)

def letters (a x : M.obj) := pick M.empty (WordSet (M:=M) a x)

theorem lettersD (a : V C F) (x : V C H₀) :
    V C (fun v => letters (M:=M) (F v) (H₀ v)) := by
  apply V.pick (r:=fun v => WordSet (M:=M) (F v) (H₀ v)) (V.const _)
  apply D.all
  let z := V.last C.up
  exact (z.mem (V.last C).up).iff ((z.mem (lengthD a x).v.up.up).and
    (labelD a.up.up x.up.up (Num.norm z)))

theorem letters_iff (a x : M.obj) (i : N M) :
    M.mem i.v (letters (M:=M) a x) ↔ i < length (M:=M) a x ∧ label a x i := by
  obtain ⟨U,h⟩ := sep (length (M:=M) a x).v
    (labelD (V.const a) (V.const x) (Num.norm (V.root M)))
  have g : WordSet (M:=M) a x U := h
  have u : letters (M:=M) a x = U :=
    pick_spec g fun v r => M.ext _ _ fun z => (r z).trans (g z).symm
  rw [u,g,asN_v]
  exact Iff.rfl

/-- A single set-valued rule on the model's actual degrees. The length, set
of L positions, and full chronological graph of prefix degrees are returned. -/
def rule (a x : M.obj) := M.ordered (length (M:=M) a x).v
  (M.ordered (letters (M:=M) a x) (cuts (M:=M) a x))

theorem ruleD (a : V C F) (x : V C H₀) : V C (fun v => rule (M:=M) (F v) (H₀ v)) :=
  (lengthD a x).v.ord ((lettersD a x).ord (cutsD a x))

theorem internal_rule (a : M.obj) :
    ∃ F : M.obj, ∀ X : Real M, ∀ y, M.atPair F (degree X) y ↔ y = rule (M:=M) a (degree X) := by
  obtain ⟨F,u⟩ := replace (M.power (M.power M.omega))
    ((V.root M).ord (ruleD (V.const a) (V.root M)))
  refine ⟨F,fun X y => ?_⟩
  rw [IU16410.Sets.atPair,u]
  constructor
  · rintro ⟨z,_,v⟩
    obtain ⟨rfl,b⟩ := op_inj v
    exact b
  rintro rfl
  refine ⟨_,(M.power_spec _ _).mpr ?_,rfl⟩
  intro z t
  obtain ⟨Y,rfl,_⟩ := (degree_spec X _).mp t
  exact (M.power_spec _ _).mpr Y.sub

end CohenWords.Internal
