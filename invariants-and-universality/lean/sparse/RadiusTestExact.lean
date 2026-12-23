module

public import FiniteGraphGeometry
public import AnchorDistance
public import Mathlib.Tactic.FinCases
public import GraphHostPooling
public import SingularSparseConnector
public import PairedSparse

@[expose] public section

open scoped Cardinal
universe u
namespace IU.Root.RadiusTest

noncomputable section
variable {V : Type u}

/-- After removing both closed pole neighborhoods, only the retained adjacency is tested. -/
def Retained (H : SimpleGraph V) (p q x : V) : Prop :=
  x ≠ p ∧ x ≠ q ∧ ¬ H.Adj p x ∧ ¬ H.Adj q x

def Principal (H : SimpleGraph V) (κ : Cardinal.{u}) (p q x : V) : Prop :=
  Retained H p q x ∧ valency H x < κ ∧ valency H x ≠ 4

def Witness (H : SimpleGraph V) (p q x : V) : Prop :=
  Retained H p q x ∧ valency H x = 4

structure Record (H : SimpleGraph V) (κ : Cardinal.{u}) (p q : V) where
  left : V
  right : V
  left_principal : Principal H κ p q left
  right_principal : Principal H κ p q right
  distinct : left ≠ right

variable (H : SimpleGraph V) (κ : Cardinal.{u}) (p q : V)

theorem Record.ext' {a b : Record H κ p q} (hL : a.left = b.left) (hR : a.right = b.right) :
    a = b := by cases a; cases b; cases hL; cases hR; rfl

def recordEmbedding : Record H κ p q ↪ V × V :=
  ⟨fun a => (a.left, a.right), fun _ _ h =>
    Record.ext' H κ p q (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

def Cert (a b : Record H κ p q) (s t : V) : Prop :=
  Witness H p q s ∧ Witness H p q t ∧
    (∀ x, H.Adj s x ∧ Retained H p q x ↔ x = a.left ∨ x = b.left ∨ x = t) ∧
    (∀ x, H.Adj t x ∧ Retained H p q x ↔ x = a.right ∨ x = b.right ∨ x = s)

theorem Cert.symm {a b : Record H κ p q} {s t : V} (h : Cert H κ p q a b s t) :
    Cert H κ p q b a s t := by
  exact ⟨h.1,h.2.1,fun x => (h.2.2.1 x).trans (by rw [or_left_comm]),
    fun x => (h.2.2.2 x).trans (by rw [or_left_comm])⟩

def DecodeAdj (a b : Record H κ p q) : Prop :=
  a.left ≠ b.left ∧ a.right ≠ b.right ∧ a.left ≠ b.right ∧ a.right ≠ b.left ∧
    H.Adj a.left b.right ∧ H.Adj b.left a.right ∧ ∃ s t, Cert H κ p q a b s t

def decoded : SimpleGraph (Record H κ p q) where
  Adj := DecodeAdj H κ p q
  symm := by
    constructor
    intro a b h
    rcases h with ⟨hl,hr,hlr,hrl,hab,hba,s,t,hs⟩
    exact ⟨Ne.symm hl,Ne.symm hr,Ne.symm hrl,Ne.symm hlr,hba,hab,s,t,hs.symm H κ p q⟩
  loopless := by constructor; intro a h; exact h.1 rfl

theorem cert_determines {a b c : Record H κ p q} {s t t' : V}
    (h : Cert H κ p q a b s t) (h' : Cert H κ p q a c s t')
    (hbL : a.left ≠ b.left) (hbR : a.right ≠ b.right) :
    b = c := by
  have ht : t = t' := by
    rcases (h'.2.2.1 t).mp ((h.2.2.1 t).mpr (Or.inr (Or.inr rfl))) with he|he|he
    · exact False.elim (a.left_principal.2.2 (he ▸ h.2.1.2))
    · exact False.elim (c.left_principal.2.2 (he ▸ h.2.1.2))
    · exact he
  subst t'
  apply Record.ext' H κ p q
  · rcases (h'.2.2.1 b.left).mp ((h.2.2.1 b.left).mpr (Or.inr (Or.inl rfl))) with he|he|he
    · exact False.elim (hbL he.symm)
    · exact he
    · exact False.elim (b.left_principal.2.2 (he.symm ▸ h.2.1.2))
  · rcases (h'.2.2.2 b.right).mp ((h.2.2.2 b.right).mpr (Or.inr (Or.inl rfl))) with he|he|he
    · exact False.elim (hbR he.symm)
    · exact he
    · exact False.elim (b.right_principal.2.2 (he.symm ▸ h.1.2))

abbrev FirstSlots (a : Record H κ p q) := {s : V // H.Adj a.left s ∧ Witness H p q s}

/-- Each decoded edge consumes its first witness, and no two neighbors
can consume the same first witness. This is a bound into the actual star. -/
def firstSlots (a : Record H κ p q) :
    ((decoded H κ p q).neighborSet a) ↪ FirstSlots H κ p q a := by
  have hA (b : (decoded H κ p q).neighborSet a) : DecodeAdj H κ p q a b.val := b.property
  let w (b : (decoded H κ p q).neighborSet a) := (hA b).2.2.2.2.2.2.choose
  have hw (b : (decoded H κ p q).neighborSet a) :
      ∃ t, Cert H κ p q a b.val (w b) t := (hA b).2.2.2.2.2.2.choose_spec
  refine ⟨fun b => ⟨w b, H.adj_symm (((hw b).choose_spec.2.2.1 a.left).mpr
    (Or.inl rfl)).1,(hw b).choose_spec.1⟩, ?_⟩
  intro b c h
  apply Subtype.ext
  have he : w b = w c := congrArg (fun x : FirstSlots H κ p q a => x.val) h
  have hc : Cert H κ p q a c.val (w b) (hw c).choose := by
    rw [he]
    exact (hw c).choose_spec
  exact cert_determines H κ p q (hw b).choose_spec hc (hA b).1 (hA b).2.1

theorem decoded_valency_le_slots (a : Record H κ p q) :
    valency (decoded H κ p q) a ≤ Cardinal.mk (FirstSlots H κ p q a) :=
  Cardinal.mk_le_of_injective (firstSlots H κ p q a).injective

theorem decoded_valency_le (a : Record H κ p q) :
    valency (decoded H κ p q) a ≤ valency H a.left :=
  (decoded_valency_le_slots H κ p q a).trans
    (Cardinal.mk_le_of_injective
      (f := fun s : FirstSlots H κ p q a => (⟨s.val,s.property.1⟩ : H.neighborSet a.left))
      (fun _ _ h => Subtype.ext (congrArg (fun v : H.neighborSet a.left => v.val) h)))

theorem decoded_valency_lt (a : Record H κ p q) :
    valency (decoded H κ p q) a < κ :=
  (decoded_valency_le H κ p q a).trans_lt a.left_principal.2.1

theorem decoded_card (hκ : ℵ₀ ≤ κ) (hV : Cardinal.mk V ≤ κ) :
    Cardinal.mk (Record H κ p q) ≤ κ := by
  calc
    _ ≤ Cardinal.mk (V × V) := Cardinal.mk_le_of_injective (recordEmbedding H κ p q).injective
    _ = Cardinal.mk V * Cardinal.mk V := by simp
    _ ≤ κ * κ := mul_le_mul' hV hV
    _ = κ := Cardinal.mul_eq_self hκ

def decodeCapped {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (Y : GraphCode κ) (p q : Y.verts) :
    CappedGraph κ := by
  let G := decoded Y.graph κ p q
  let h := decoded_card Y.graph κ p q hκ Y.cardVertsLe
  refine ⟨GraphCode.ofGraph G h,fun x => ?_⟩
  let e := GraphCode.normalIso G h
  rw [valency_iso e.symm]
  exact decoded_valency_lt Y.graph κ p q (e.symm x)

section Concrete

variable {A : Type u} (G : SimpleGraph V)

abbrev Payload := V ⊕ G.edgeSet
abbrev Side := Payload G ⊕ Option A
abbrev Frame := Side (A := A) G ⊕ Side (A := A) G

variable (place : Payload G → A)

def crossing : Side (A := A) G → Side (A := A) G → Prop
  | .inl (.inl x), .inl (.inl y) => G.Adj x y
  | .inl (.inl x), .inl (.inr e) => x ∈ e.val
  | .inl (.inr e), .inl (.inl y) => y ∈ e.val
  | .inl (.inr e), .inl (.inr f) => e = f
  | .inl i, .inr a => a = some (place i)
  | .inr a, .inl i => a = some (place i)
  | .inr _, .inr _ => True

theorem crossing_comm {a b : Side (A := A) G} (h : crossing G place a b) :
    crossing G place b a := by
  rcases a with ((x|e)|a) <;> rcases b with ((y|f)|b)
  · exact G.adj_symm h
  · exact h
  · exact h
  · exact h
  · exact Eq.symm h
  all_goals exact h

def FrameAdj : Frame (A := A) G → Frame (A := A) G → Prop
  | .inl a,.inr b => crossing G place a b
  | .inr a,.inl b => crossing G place a b
  | _,_ => False

def frame : SimpleGraph (Frame (A := A) G) where
  Adj := FrameAdj G place
  symm := by
    constructor
    rintro (a|a) (b|b) h
    · exact h
    · exact crossing_comm G place h
    · exact crossing_comm G place h
    · exact h
  loopless := by constructor; rintro (a|a) h <;> exact h

def leftOld (x : V) : Frame (A := A) G := .inl (.inl (.inl x))
def rightOld (x : V) : Frame (A := A) G := .inr (.inl (.inl x))
def leftTip (e : G.edgeSet) : Frame (A := A) G := .inl (.inl (.inr e))
def rightTip (e : G.edgeSet) : Frame (A := A) G := .inr (.inl (.inr e))
def leftAnchor (a : Option A) : Frame (A := A) G := .inl (.inr a)
def rightAnchor (a : Option A) : Frame (A := A) G := .inr (.inr a)

theorem retained_iff_payload (x : Frame (A := A) G) :
    Retained (frame G place) (leftAnchor G none) (rightAnchor G none) x ↔
      ∃ i : Payload G, x = Sum.inl (Sum.inl i) ∨ x = Sum.inr (Sum.inl i) := by
  rcases x with ((i|a)|(i|a)) <;>
    simp [Retained,frame,FrameAdj,crossing,leftAnchor,rightAnchor]

def sideSwap : frame G place ≃g frame G place where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by rintro (a|a) (b|b) <;> rfl

theorem principalNeighbors (x : V) (y : Frame (A := A) G) :
    (frame G place).Adj (leftOld G x) y ↔
      (∃ a : G.neighborSet x, y = rightOld G a.val) ∨
      (∃ e : {e : G.edgeSet // x ∈ e.val}, y = rightTip G e.val) ∨
      y = rightAnchor G (some (place (.inl x))) := by
  rcases y with (((y|e)|a)|((y|e)|a)) <;>
    simp [frame,FrameAdj,crossing,leftOld,rightOld,rightTip,rightAnchor]

theorem witnessNeighbors (e : G.edgeSet) (y : Frame (A := A) G) :
    (frame G place).Adj (rightTip G e) y ↔
      y = leftOld G (EdgeOrientation.left e) ∨
      y = leftOld G (EdgeOrientation.right e) ∨
      y = leftTip G e ∨
      y = leftAnchor G (some (place (.inr e))) := by
  rcases y with (((y|f)|a)|((y|f)|a))
  · have hy : y ∈ e.val ↔ y = EdgeOrientation.left e ∨ y = EdgeOrientation.right e := by
      rw [EdgeOrientation.represent e, Sym2.mem_iff]
    simpa [frame,FrameAdj,crossing,rightTip,leftOld,leftTip,leftAnchor] using hy
  · simpa [frame,FrameAdj,crossing,rightTip,leftOld,leftTip,leftAnchor] using (eq_comm : e = f ↔ f = e)
  · simp [frame,FrameAdj,crossing,rightTip,leftOld,leftTip,leftAnchor]
  all_goals simp [frame,FrameAdj,rightTip,leftOld,leftTip,leftAnchor]

def incidentEquiv (x : V) : {e : G.edgeSet // x ∈ e.val} ≃ G.neighborSet x := by
  classical
  exact (Equiv.ofBijective
    (fun e : {e : G.edgeSet // x ∈ e.val} => (⟨e.val.val,e.val.property,e.property⟩ : G.incidenceSet x))
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y : G.incidenceSet x => y.val) h)),
      fun ⟨e,he,hx⟩ => ⟨⟨⟨e,he⟩,hx⟩,rfl⟩⟩).trans (G.incidenceSetEquivNeighborSet x)

def principalStar (x : V) :
    ((G.neighborSet x ⊕ {e : G.edgeSet // x ∈ e.val}) ⊕ ULift.{u} Unit) ≃
      (frame G place).neighborSet (leftOld G x) := by
  apply Equiv.ofBijective
    (fun s => match s with
      | .inl (.inl y) => ⟨rightOld G y.val,y.property⟩
      | .inl (.inr e) => ⟨rightTip G e.val,e.property⟩
      | .inr _ => ⟨rightAnchor G (some (place (.inl x))),rfl⟩)
  constructor
  · rintro ((a|a)|⟨⟨⟩⟩) ((b|b)|⟨⟨⟩⟩) h
    all_goals
      first
      | rfl
      | have hh := congrArg (fun z : (frame G place).neighborSet (leftOld G x) => z.val) h
        simp only [rightOld,rightTip,rightAnchor,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq] at hh
        all_goals
          first
          | exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext hh))
          | exact congrArg Sum.inl (congrArg Sum.inr (Subtype.ext hh))
  · rintro ⟨y,hy⟩
    rcases (principalNeighbors G place x y).mp hy with ⟨a,rfl⟩|⟨e,rfl⟩|rfl
    · exact ⟨.inl (.inl a),rfl⟩
    · exact ⟨.inl (.inr e),rfl⟩
    · exact ⟨.inr (ULift.up ()),rfl⟩

theorem principal_valency (x : V) :
    valency (frame G place) (leftOld G x) = valency G x + valency G x + 1 := by
  rw [valency, ← Cardinal.mk_congr (principalStar G place x)]
  simp [Cardinal.mk_sum, Cardinal.mk_congr (incidentEquiv G x), valency]

theorem principal_valency_right (x : V) :
    valency (frame G place) (rightOld G x) = valency G x + valency G x + 1 :=
  (valency_iso (sideSwap G place) (leftOld G x)).symm.trans (principal_valency G place x)

def witnessItem (e : G.edgeSet) (i : Fin 4) : Frame (A := A) G :=
  if i = 0 then leftOld G (EdgeOrientation.left e)
  else if i = 1 then leftOld G (EdgeOrientation.right e)
  else if i = 2 then leftTip G e
  else leftAnchor G (some (place (.inr e)))

theorem witnessItem_adj (e : G.edgeSet) (i : Fin 4) :
    (frame G place).Adj (rightTip G e) (witnessItem G place e i) := by
  apply (witnessNeighbors G place e _).mpr
  fin_cases i <;> simp [witnessItem]

theorem witnessItem_inj (e : G.edgeSet) :
    Function.Injective (witnessItem G place e) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [witnessItem,leftOld,leftTip,leftAnchor,EdgeOrientation.ne e,(EdgeOrientation.ne e).symm] at *

def witnessStar (e : G.edgeSet) : ULift.{u} (Fin 4) ≃ (frame G place).neighborSet (rightTip G e) := by
  apply Equiv.ofBijective (fun i => ⟨witnessItem G place e i.down, witnessItem_adj G place e i.down⟩)
  constructor
  · intro i j h
    exact ULift.ext (witnessItem_inj G place e (congrArg Subtype.val h))
  · rintro ⟨y,hy⟩
    rcases (witnessNeighbors G place e y).mp hy with rfl|rfl|rfl|rfl
    · exact ⟨ULift.up 0,by apply Subtype.ext; simp [witnessItem]⟩
    · exact ⟨ULift.up 1,by apply Subtype.ext; simp [witnessItem]⟩
    · exact ⟨ULift.up 2,by apply Subtype.ext; simp [witnessItem]⟩
    · exact ⟨ULift.up 3,by apply Subtype.ext; simp [witnessItem]⟩

theorem witness_valency (e : G.edgeSet) :
    valency (frame G place) (rightTip G e) = 4 := by
  rw [valency, ← Cardinal.mk_congr (witnessStar G place e)]
  simp

theorem witness_valency_left (e : G.edgeSet) :
    valency (frame G place) (leftTip G e) = 4 :=
  (valency_iso (sideSwap G place) (leftTip G e)).trans (witness_valency G place e)

theorem oldDegree_ne_four (d : Cardinal.{u}) : d + d + 1 ≠ 4 := by
  by_cases hd : ℵ₀ ≤ d
  · rw [Cardinal.add_eq_self hd,Cardinal.add_one_eq hd]
    exact (Cardinal.natCast_lt_aleph0 (n := 4)).trans_le hd |>.ne.symm
  · obtain ⟨n,rfl⟩ := Cardinal.lt_aleph0.mp (lt_of_not_ge hd)
    intro h
    have hn : n + n + 1 = 4 := by exact_mod_cast h
    omega

theorem oldDegree_cap {d κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hd : d < κ) :
    d + d + 1 < κ := Cardinal.add_one_lt_of_lt hκ (Cardinal.add_lt_of_lt hκ hd hd)

theorem retained_leftPayload (i : Payload G) :
    Retained (frame G place) (leftAnchor G none) (rightAnchor G none) (.inl (.inl i)) :=
  (retained_iff_payload G place _).mpr ⟨i,Or.inl rfl⟩

theorem retained_rightPayload (i : Payload G) :
    Retained (frame G place) (leftAnchor G none) (rightAnchor G none) (.inr (.inl i)) :=
  (retained_iff_payload G place _).mpr ⟨i,Or.inr rfl⟩

theorem not_retained_leftAnchor (j : Option A) :
    ¬ Retained (frame G place) (leftAnchor G none) (rightAnchor G none) (leftAnchor G j) := by
  intro h
  obtain ⟨i,h⟩ := (retained_iff_payload G place _).mp h
  rcases h with h|h <;> simp [leftAnchor] at h

theorem not_retained_rightAnchor (j : Option A) :
    ¬ Retained (frame G place) (leftAnchor G none) (rightAnchor G none) (rightAnchor G j) := by
  intro h
  obtain ⟨i,h⟩ := (retained_iff_payload G place _).mp h
  rcases h with h|h <;> simp [rightAnchor] at h

variable {W : Type u} {K : SimpleGraph W}
variable (f : frame G place ↪g K) (hf : PreservesValency (frame G place) K f)

abbrev PoleL := f (leftAnchor G none)
abbrev PoleR := f (rightAnchor G none)

theorem retained_map_iff (x : Frame (A := A) G) :
    Retained K (PoleL G place f) (PoleR G place f) (f x) ↔
      Retained (frame G place) (leftAnchor G none) (rightAnchor G none) x := by
  simp [Retained,f.injective.eq_iff, f.map_adj_iff]

include hf in
theorem mapped_star (x : Frame (A := A) G) (h : valency (frame G place) x < ℵ₀) (z : W) :
    K.Adj (f x) z ↔ ∃ y, (frame G place).Adj x y ∧ f y = z := by
  let : Finite ((frame G place).neighborSet x) := Cardinal.mk_lt_aleph0_iff.mp h
  have hv := fillsStar_of_finite (frame G place) K f.toHom f.injective hf x
  exact (Set.ext_iff.mp hv z).symm

def recordOf {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hd : ∀ x, valency G x < κ) (x : V) :
    Record K κ (PoleL G place f) (PoleR G place f) where
  left := f (leftOld G x)
  right := f (rightOld G x)
  left_principal := ⟨(retained_map_iff G place f _).2 (retained_leftPayload G place (.inl x)),
    ((hf _).symm.trans (principal_valency G place x)).trans_lt (oldDegree_cap hκ (hd x)),
    ((hf _).symm.trans (principal_valency G place x)).trans_ne (oldDegree_ne_four _)⟩
  right_principal := ⟨(retained_map_iff G place f _).2 (retained_rightPayload G place (.inl x)),
    ((hf _).symm.trans (principal_valency_right G place x)).trans_lt (oldDegree_cap hκ (hd x)),
    ((hf _).symm.trans (principal_valency_right G place x)).trans_ne (oldDegree_ne_four _)⟩
  distinct h := by have hh := f.injective h; simp [leftOld,rightOld] at hh

include hf in
theorem mapped_retained_star
    (v a b c : Frame (A := A) G)
    (hfin : valency (frame G place) v < ℵ₀)
    (ha : Retained (frame G place) (leftAnchor G none) (rightAnchor G none) a)
    (hb : Retained (frame G place) (leftAnchor G none) (rightAnchor G none) b)
    (hc : Retained (frame G place) (leftAnchor G none) (rightAnchor G none) c)
    (hstar : ∀ z, (frame G place).Adj v z ∧
      Retained (frame G place) (leftAnchor G none) (rightAnchor G none) z ↔ z = a ∨ z = b ∨ z = c)
    (x : W) :
    K.Adj (f v) x ∧ Retained K (PoleL G place f) (PoleR G place f) x ↔
      x = f a ∨ x = f b ∨ x = f c := by
  rw [mapped_star G place f hf v hfin x]
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,hr⟩
    rcases (hstar z).mp ⟨hz,(retained_map_iff G place f _).1 hr⟩ with rfl|rfl|rfl <;> simp
  · rintro (rfl|rfl|rfl)
    · exact ⟨⟨a,((hstar a).2 (Or.inl rfl)).1,rfl⟩,(retained_map_iff G place f _).2 ha⟩
    · exact ⟨⟨b,((hstar b).2 (Or.inr (Or.inl rfl))).1,rfl⟩,(retained_map_iff G place f _).2 hb⟩
    · exact ⟨⟨c,((hstar c).2 (Or.inr (Or.inr rfl))).1,rfl⟩,(retained_map_iff G place f _).2 hc⟩

theorem rightTip_retained_star (e : G.edgeSet) (z : Frame (A := A) G) :
    (frame G place).Adj (rightTip G e) z ∧
      Retained (frame G place) (leftAnchor G none) (rightAnchor G none) z ↔
        z = leftOld G (EdgeOrientation.left e) ∨ z = leftOld G (EdgeOrientation.right e) ∨ z = leftTip G e := by
  rw [witnessNeighbors G place]
  constructor
  · rintro ⟨(rfl|rfl|rfl|rfl),hh⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact False.elim (not_retained_leftAnchor G place _ hh)
  · rintro (rfl|rfl|rfl)
    · exact ⟨Or.inl rfl,retained_leftPayload G place _⟩
    · exact ⟨Or.inr (Or.inl rfl),retained_leftPayload G place _⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)),retained_leftPayload G place _⟩

theorem retained_swap_iff (z : Frame (A := A) G) :
    Retained (frame G place) (leftAnchor G none) (rightAnchor G none) (sideSwap G place z) ↔
      Retained (frame G place) (leftAnchor G none) (rightAnchor G none) z := by
  have h₁ : sideSwap G place (leftAnchor G none) = rightAnchor G none := rfl
  have h₂ : sideSwap G place (rightAnchor G none) = leftAnchor G none := rfl
  unfold Retained
  rw [← h₂, (sideSwap G place).injective.ne_iff, (sideSwap G place).map_adj_iff]
  rw [← h₁, (sideSwap G place).injective.ne_iff, (sideSwap G place).map_adj_iff]
  tauto

theorem leftTip_retained_star (e : G.edgeSet) (z : Frame (A := A) G) :
    (frame G place).Adj (leftTip G e) z ∧
      Retained (frame G place) (leftAnchor G none) (rightAnchor G none) z ↔
        z = rightOld G (EdgeOrientation.left e) ∨ z = rightOld G (EdgeOrientation.right e) ∨ z = rightTip G e := by
  have he : sideSwap G place (leftTip G e) = rightTip G e := rfl
  rw [← retained_swap_iff G place z, ← (sideSwap G place).map_adj_iff,he,rightTip_retained_star]
  change _ = sideSwap G place (rightOld G (EdgeOrientation.left e)) ∨
    _ = sideSwap G place (rightOld G (EdgeOrientation.right e)) ∨
    _ = sideSwap G place (rightTip G e) ↔ _
  simp only [(sideSwap G place).injective.eq_iff]

theorem frame_certificate {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hd : ∀ x, valency G x < κ)
    (e : G.edgeSet) :
    Cert K κ (PoleL G place f) (PoleR G place f)
      (recordOf G place f hf hκ hd (EdgeOrientation.left e))
      (recordOf G place f hf hκ hd (EdgeOrientation.right e))
      (f (rightTip G e)) (f (leftTip G e)) := by
  have hR := witness_valency G place e
  have hL := witness_valency_left G place e
  refine ⟨⟨(retained_map_iff G place f _).2 (retained_rightPayload G place _),(hf _).symm.trans hR⟩,
    ⟨(retained_map_iff G place f _).2 (retained_leftPayload G place _),(hf _).symm.trans hL⟩,?_,?_⟩
  · exact mapped_retained_star G place f hf _ _ _ _
      (hR.trans_lt (Cardinal.natCast_lt_aleph0 (n := 4))) (retained_leftPayload G place _)
      (retained_leftPayload G place _) (retained_leftPayload G place _)
      (rightTip_retained_star G place e)
  · exact mapped_retained_star G place f hf _ _ _ _
      (hL.trans_lt (Cardinal.natCast_lt_aleph0 (n := 4))) (retained_rightPayload G place _)
      (retained_rightPayload G place _) (retained_rightPayload G place _)
      (leftTip_retained_star G place e)

def readEmbedding {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hd : ∀ x, valency G x < κ) :
    G ↪g decoded K κ (PoleL G place f) (PoleR G place f) where
  toFun := recordOf G place f hf hκ hd
  inj' := by
    intro x y h
    have hp := f.injective (congrArg Record.left h)
    exact (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj hp)))
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      exact f.map_adj_iff.mp h.2.2.2.2.1
    · intro h
      have neL : f (leftOld G x) ≠ f (leftOld G y) := by
        intro he
        exact h.ne (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (f.injective he))))
      have neR : f (rightOld G x) ≠ f (rightOld G y) := by
        intro he
        exact h.ne (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (f.injective he))))
      have neLR (a b : V) : f (leftOld G a) ≠ f (rightOld G b) := by
        intro he
        have hh := f.injective he
        simp [leftOld,rightOld] at hh
      let e : G.edgeSet := ⟨s(x,y),by simpa using h⟩
      have he : s(x,y) = s(EdgeOrientation.left e,EdgeOrientation.right e) :=
        EdgeOrientation.represent e
      have hc := frame_certificate G place f hf hκ hd e
      refine ⟨neL,neR,neLR _ _,(neLR _ _).symm,f.toHom.map_adj (show (frame G place).Adj (leftOld G x) (rightOld G y) from h),
        f.toHom.map_adj (show (frame G place).Adj (leftOld G y) (rightOld G x) from h.symm),
        f (rightTip G e),f (leftTip G e),?_⟩
      rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩|⟨hx,hy⟩
      · rw [hx,hy]; exact hc
      · rw [hx,hy]; exact hc.symm K κ _ _

include hf in
theorem finite_read_slots {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hd : ∀ x, valency G x < κ)
    (x : V) (hx : valency G x < ℵ₀) :
    Cardinal.mk (FirstSlots K κ (PoleL G place f) (PoleR G place f)
      (recordOf G place f hf hκ hd x)) ≤ valency G x := by
  let y := recordOf G place f hf hκ hd x
  let read (e : {e : G.edgeSet // x ∈ e.val}) := f (rightTip G e.val)
  have hsize : valency (frame G place) (leftOld G x) < ℵ₀ := by
    rw [principal_valency G place]
    exact Cardinal.add_lt_aleph0 (Cardinal.add_lt_aleph0 hx hx) Cardinal.one_lt_aleph0
  have hsub : {z : W | K.Adj y.left z ∧ Witness K (PoleL G place f) (PoleR G place f) z}
      ⊆ Set.range read := by
    rintro z ⟨ha,hw⟩
    obtain ⟨v,hv,rfl⟩ := (mapped_star G place f hf _ hsize z).mp ha
    rcases (principalNeighbors G place x v).mp hv with ⟨a,rfl⟩|⟨e,rfl⟩|rfl
    · have he := (hf (rightOld G a.val)).trans hw.2
      rw [principal_valency_right G place] at he
      exact (oldDegree_ne_four _ he).elim
    · exact ⟨e,rfl⟩
    · have he := (retained_map_iff G place f _).1 hw.1
      exact (not_retained_rightAnchor G place _ he).elim
  exact (Cardinal.mk_subtype_le_of_subset hsub).trans
    (Cardinal.mk_range_le.trans_eq (Cardinal.mk_congr (incidentEquiv G x)))

theorem read_valency {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hd : ∀ x, valency G x < κ) :
    PreservesValency G (decoded K κ (PoleL G place f) (PoleR G place f))
      (readEmbedding G place f hf hκ hd) := by
  intro x
  let e := readEmbedding G place f hf hκ hd
  change valency G x = valency (decoded K κ (PoleL G place f) (PoleR G place f)) (e x)
  apply le_antisymm
  · exact Cardinal.mk_le_of_injective
      (f := fun y : G.neighborSet x => (⟨e y.val,e.toHom.map_adj y.property⟩ :
        (decoded K κ (PoleL G place f) (PoleR G place f)).neighborSet (e x)))
      (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
  · by_cases hx : ℵ₀ ≤ valency G x
    · refine (decoded_valency_le K κ _ _ (e x)).trans ?_
      change valency K (f (leftOld G x)) ≤ valency G x
      rw [← hf _,principal_valency G place,Cardinal.add_eq_self hx,Cardinal.add_one_eq hx]
    · exact (decoded_valency_le_slots K κ _ _ (e x)).trans
        (finite_read_slots G place f hf hκ hd x (lt_of_not_ge hx))

end Concrete

section Geometry

variable {A : Type u} (G : SimpleGraph V) (place : Payload G → A)

def homeAnchor : Side (A := A) G → Option A
  | .inl x => some (place x)
  | .inr a => a

theorem toRightAnchor (x : Side (A := A) G) :
    (frame G place).Adj (.inl x) (rightAnchor G (homeAnchor G place x)) := by
  rcases x with ((x|e)|a) <;> first | exact rfl | trivial

theorem toLeftAnchor (x : Side (A := A) G) :
    (frame G place).Adj (.inr x) (leftAnchor G (homeAnchor G place x)) := by
  rcases x with ((x|e)|a) <;> first | exact rfl | trivial

theorem cross_distance (x y : Side (A := A) G) :
    (frame G place).edist (.inl x) (.inr y) ≤ 3 := by
  let K := frame G place
  let a := rightAnchor G (homeAnchor G place x)
  let b := leftAnchor G (homeAnchor G place y)
  let w : K.Walk (.inl x) (.inr y) :=
    .cons (toRightAnchor G place x)
      (.cons (show K.Adj a b from trivial)
        (.cons (K.adj_symm (toLeftAnchor G place y)) .nil))
  exact w.edist_le.trans (by simp [w,SimpleGraph.Walk.length])

theorem same_left_distance (x y : Side (A := A) G) :
    (frame G place).edist (.inl x) (.inl y) ≤ 4 := by
  let K := frame G place
  let a := rightAnchor G (homeAnchor G place x)
  let b := rightAnchor G (homeAnchor G place y)
  let p := leftAnchor (A := A) G none
  let w : K.Walk (.inl x) (.inl y) :=
    .cons (toRightAnchor G place x)
      (.cons (show K.Adj a p from trivial)
        (.cons (show K.Adj p b from trivial)
          (.cons (K.adj_symm (toRightAnchor G place y)) .nil)))
  exact w.edist_le.trans (by simp [w,SimpleGraph.Walk.length])

theorem frame_edist_le_four (x y : Frame (A := A) G) :
    (frame G place).edist x y ≤ 4 := by
  rcases x with (x|x) <;> rcases y with (y|y)
  · exact same_left_distance G place x y
  · exact (cross_distance G place x y).trans (by decide)
  · rw [SimpleGraph.edist_comm]
    exact (cross_distance G place y x).trans (by decide)
  · have h := preservesEDist_of_iso (sideSwap G place) (Sum.inl x) (Sum.inl y)
    exact h ▸ same_left_distance G place x y

theorem pole_eccent_le : (frame G place).eccent (leftAnchor (A := A) G none) ≤ 3 := by
  let K := frame G place
  apply (K.eccent_le_iff _ _).mpr
  rintro (x|x)
  · let w : K.Walk (leftAnchor (A := A) G none) (.inl x) :=
      .cons (show K.Adj (leftAnchor (A := A) G none) (rightAnchor G (homeAnchor G place x)) from trivial)
        (.cons (K.adj_symm (toRightAnchor G place x)) .nil)
    exact w.edist_le.trans (by simp [w,SimpleGraph.Walk.length]; decide)
  · exact cross_distance G place (.inr none) x

theorem frame_connected : (frame G place).Connected := by
  let K := frame G place
  let : Nonempty (Frame (A := A) G) := ⟨leftAnchor G none⟩
  exact K.connected_of_ediam_ne_top ((K.ediam_le_iff.mpr (frame_edist_le_four G place)).trans_lt
    (show (4 : ℕ∞) < ⊤ by decide)).ne

def frameColor : Frame (A := A) G → Fin 2
  | .inl _ => 0
  | .inr _ => 1

theorem frame_bipartite : BipartiteWitness (frame G place) := by
  refine ⟨frameColor G,?_⟩
  rintro (x|x) (y|y) h
  · exact h.elim
  · change (0 : Fin 2) ≠ 1; decide
  · change (1 : Fin 2) ≠ 0; decide
  · exact h.elim

theorem opposite_no_common (x y : Side (A := A) G) :
    (frame G place).commonNeighbors (.inl x) (.inr y) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro (z|z) ⟨h₁,h₂⟩
  · exact h₁
  · exact h₂

theorem enat_next {n : ℕ} {x : ℕ∞} (h : (n : ℕ∞) < x) : ((n+1 : ℕ) : ℕ∞) ≤ x :=
  ENat.recTopCoe (fun _ => le_top)
    (fun _ hx => ENat.natCast_le_natCast.mpr (ENat.natCast_lt_natCast.mp hx)) x h

theorem left_far {κ : Cardinal.{u}} (hV : Cardinal.mk V = κ)
    (x : Side (A := A) G) (hx : valency (frame G place) (.inl x) < κ) :
    ∃ z : Frame (A := A) G, 3 ≤ (frame G place).edist (.inl x) z := by
  have h : ∃ y : V, ¬ (frame G place).Adj (.inl x) (rightOld G y) := by
    by_contra! h
    have hm : Cardinal.mk V ≤ valency (frame G place) (.inl x) :=
      Cardinal.mk_le_of_injective
        (f := fun y : V => (⟨rightOld G y,h y⟩ : (frame G place).neighborSet (.inl x)))
        (fun _ _ he => Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val he))))
    exact hx.not_ge (hV ▸ hm)
  obtain ⟨y,hy⟩ := h
  refine ⟨rightOld G y,enat_next (n := 2) ?_⟩
  exact SimpleGraph.two_lt_edist_iff.mpr ⟨by simp [rightOld],hy,opposite_no_common G place _ _⟩

theorem frame_radius {κ : Cardinal.{u}} (hV : Cardinal.mk V = κ)
    (hcap : ∀ z, valency (frame G place) z < κ) : (frame G place).radius = 3 := by
  apply le_antisymm (SimpleGraph.radius_le_eccent.trans (pole_eccent_le G place))
  apply le_iInf
  rintro (z|z)
  · obtain ⟨w,hw⟩ := left_far G place hV z (hcap _)
    exact hw.trans SimpleGraph.edist_le_eccent
  · obtain ⟨w,hw⟩ := left_far G place hV z (hcap _)
    have h := preservesEDist_of_iso (sideSwap G place) (Sum.inl z) w
    exact (h ▸ hw).trans SimpleGraph.edist_le_eccent

def flipColor : ℕ → Bool → Bool
  | 0,b => b
  | n+1,b => !(flipColor n b)

def onRight : Frame (A := A) G → Bool
  | .inl _ => false
  | .inr _ => true

theorem adjacent_flip {x y : Frame (A := A) G} (h : (frame G place).Adj x y) :
    onRight G x = !onRight G y := by
  rcases x with (x|x) <;> rcases y with (y|y) <;> first | rfl | exact h.elim

theorem walk_flip {x y : Frame (A := A) G} (w : (frame G place).Walk x y) :
    onRight G x = flipColor w.length (onRight G y) := by
  induction w with
  | nil => rfl
  | cons h _ ih =>
    rw [SimpleGraph.Walk.length_cons,flipColor,← ih]
    exact adjacent_flip G place h

theorem left_leaf_neighbor (x : V) (hx : ∀ y, ¬ G.Adj x y)
    (z : Frame (A := A) G) :
    (frame G place).Adj (leftOld G x) z → z = rightAnchor G (some (place (.inl x))) := by
  intro h
  rcases (principalNeighbors G place x z).mp h with ⟨y,_⟩|⟨e,_⟩|h
  · exact (hx y.val y.property).elim
  · exact (hx ((incidentEquiv G x) e).val ((incidentEquiv G x) e).property).elim
  · exact h

theorem frame_ediam_of_two_leaves (a b : V) (hne : a ≠ b)
    (ha : ∀ y, ¬ G.Adj a y) (hb : ∀ y, ¬ G.Adj b y)
    (hp : place (.inl a) ≠ place (.inl b)) : (frame G place).ediam = 4 := by
  let K := frame G place
  apply le_antisymm (K.ediam_le_iff.mpr (frame_edist_le_four G place))
  have hd : (2 : ℕ∞) < K.edist (leftOld G a) (leftOld G b) := by
    apply SimpleGraph.two_lt_edist_iff.mpr
    refine ⟨fun h => hne (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))),fun h => h,?_⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz₁,hz₂⟩
    exact hp (Option.some.inj (Sum.inr.inj (Sum.inr.inj
      ((left_leaf_neighbor G place a ha z hz₁).symm.trans (left_leaf_neighbor G place b hb z hz₂)))))
  have hne3 : K.edist (leftOld G a) (leftOld G b) ≠ 3 := by
    intro he
    have he' : K.edist (leftOld G a) (leftOld G b) = ((3 : ℕ) : ℕ∞) := he
    obtain ⟨w,hw⟩ := K.exists_walk_of_edist_eq_coe he'
    have hh := walk_flip G place w
    rw [hw] at hh
    contradiction
  exact (enat_next (n := 3) (lt_of_le_of_ne (enat_next (n := 2) hd) hne3.symm)).trans
    SimpleGraph.edist_le_ediam

theorem frame_diam_of_two_leaves (a b : V) (hne : a ≠ b)
    (ha : ∀ y, ¬ G.Adj a y) (hb : ∀ y, ¬ G.Adj b y)
    (hp : place (.inl a) ≠ place (.inl b)) : (frame G place).diam = 4 := by
  rw [SimpleGraph.diam,frame_ediam_of_two_leaves G place a b hne ha hb hp]
  rfl

end Geometry

section Budgets

variable {A : Type u} (G : SimpleGraph V) (place : Payload G → A)

def anchorStar (a : Option A) :
    (((Option A) ⊕ {x : Payload G // a = some (place x)})) ≃
      (frame G place).neighborSet (leftAnchor G a) := by
  apply Equiv.ofBijective (fun p => match p with
    | .inl b => ⟨rightAnchor G b,trivial⟩
    | .inr x => ⟨.inr (.inl x.val),by rcases x with ⟨(x|e),h⟩ <;> exact h⟩)
  constructor
  · rintro (y|y) (z|z) h
    all_goals
      have hh := congrArg (fun x : (frame G place).neighborSet (leftAnchor G a) => x.val) h
      simp only [rightAnchor,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq] at hh
    · exact congrArg Sum.inl hh
    · exact congrArg Sum.inr (Subtype.ext hh)
  · rintro ⟨((x|b)|(x|b)),h⟩
    · exact h.elim
    · exact h.elim
    · have hc : a = some (place x) := by cases x <;> exact h
      exact ⟨.inr ⟨x,hc⟩,rfl⟩
    · exact ⟨.inl b,rfl⟩

theorem anchor_valency (a : Option A) :
    valency (frame G place) (leftAnchor G a) =
      Cardinal.mk (Option A) + Cardinal.mk {x : Payload G // a = some (place x)} := by
  rw [valency,← Cardinal.mk_congr (anchorStar G place a)]
  simp

theorem anchor_right_valency (a : Option A) :
    valency (frame G place) (rightAnchor G a) =
      Cardinal.mk (Option A) + Cardinal.mk {x : Payload G // a = some (place x)} :=
  (valency_iso (sideSwap G place) (leftAnchor G a)).symm.trans (anchor_valency G place a)

theorem option_fiber_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (h : ∀ i, Cardinal.mk {x : Payload G // place x = i} < κ) (a : Option A) :
    Cardinal.mk {x : Payload G // a = some (place x)} < κ := by
  cases a with
  | none =>
    let : IsEmpty {x : Payload G // none = some (place x)} := ⟨fun ⟨_,hs⟩ => by cases hs⟩
    rw [Cardinal.mk_eq_zero]
    exact (Cardinal.aleph0_pos.trans_le hκ)
  | some i =>
    have he : {x : Payload G // some i = some (place x)} ≃ {x : Payload G // place x = i} :=
      Equiv.subtypeEquivRight fun _ => by simp [eq_comm]
    rw [Cardinal.mk_congr he]
    exact h i

theorem frame_cap {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hA : Cardinal.mk A < κ)
    (hg : ∀ x, valency G x < κ)
    (hp : ∀ i, Cardinal.mk {x : Payload G // place x = i} < κ) (z : Frame (A := A) G) :
    valency (frame G place) z < κ := by
  have hopt : Cardinal.mk (Option A) < κ := by
    simpa using Cardinal.add_one_lt_of_lt hκ hA
  rcases z with (((x|e)|a)|((x|e)|a))
  · exact (principal_valency G place x).trans_lt (oldDegree_cap hκ (hg x))
  · exact (witness_valency_left G place e).trans_lt ((Cardinal.natCast_lt_aleph0 (n := 4)).trans_le hκ)
  · exact (anchor_valency G place a).trans_lt (Cardinal.add_lt_of_lt hκ hopt (option_fiber_lt G place hκ hp a))
  · exact (principal_valency_right G place x).trans_lt (oldDegree_cap hκ (hg x))
  · exact (witness_valency G place e).trans_lt ((Cardinal.natCast_lt_aleph0 (n := 4)).trans_le hκ)
  · exact (anchor_right_valency G place a).trans_lt (Cardinal.add_lt_of_lt hκ hopt (option_fiber_lt G place hκ hp a))

def edgeToPair : G.edgeSet ↪ V × V :=
  ⟨fun e => (EdgeOrientation.left e,EdgeOrientation.right e), by
    intro e f h
    apply Subtype.ext
    have hl : EdgeOrientation.left e = EdgeOrientation.left f := congrArg Prod.fst h
    have hr : EdgeOrientation.right e = EdgeOrientation.right f := congrArg Prod.snd h
    rw [EdgeOrientation.represent e,EdgeOrientation.represent f,hl,hr]⟩

theorem payload_card {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hv : Cardinal.mk V ≤ κ) :
    Cardinal.mk (Payload G) ≤ κ := by
  have he : Cardinal.mk G.edgeSet ≤ κ :=
    (Cardinal.mk_le_of_injective (edgeToPair G).injective).trans
      (by simpa only [Cardinal.mk_prod,Cardinal.lift_id] using
        (mul_le_mul' hv hv).trans_eq (Cardinal.mul_eq_self hκ))
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact (add_le_add hv he).trans_eq (Cardinal.add_eq_self hκ)

theorem frame_card {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hA : Cardinal.mk A < κ) (hV : Cardinal.mk V = κ) :
    Cardinal.mk (Frame (A := A) G) = κ := by
  apply le_antisymm
  · have ho : Cardinal.mk (Option A) ≤ κ := by
      simpa using (Cardinal.add_one_lt_of_lt hκ hA).le
    have hs : Cardinal.mk (Side (A := A) G) ≤ κ := by
      rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
      exact (add_le_add (payload_card G hκ hV.le) ho).trans_eq (Cardinal.add_eq_self hκ)
    simp only [Cardinal.mk_sum,Cardinal.lift_id]
    exact (add_le_add hs hs).trans_eq (Cardinal.add_eq_self hκ)
  · rw [← hV]
    exact Cardinal.mk_le_of_injective
      (f := leftOld (A := A) G) (fun _ _ h => Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))

end Budgets

section Padding
variable (G : SimpleGraph V) (κ : Cardinal.{u})

abbrev Pad := V ⊕ (κ.out ⊕ ULift.{u} Bool)

def PadAdj : Pad (V := V) κ → Pad (V := V) κ → Prop
  | .inl x,.inl y => G.Adj x y
  | _,_ => False

def padded : SimpleGraph (Pad (V := V) κ) where
  Adj := PadAdj G κ
  symm := by
    constructor
    rintro (x|x) (y|y) h <;> first | exact G.adj_symm h | exact h
  loopless := by
    constructor
    rintro (x|x) h
    · exact G.loopless.irrefl _ h
    · exact h

def padIn : G ↪g padded G κ :=
  { toFun := Sum.inl, inj' := fun _ _ h => Sum.inl.inj h, map_rel_iff' := Iff.rfl }

def reserved (b : Bool) : Pad (V := V) κ := .inr (.inr (ULift.up b))

theorem reserved_ne : reserved (V := V) κ false ≠ reserved κ true := by
  intro h
  have hh := congrArg ULift.down (Sum.inr.inj (Sum.inr.inj h))
  contradiction

theorem reserved_isolated (b : Bool) (x : Pad (V := V) κ) :
    ¬ (padded G κ).Adj (reserved κ b) x := by
  cases x <;> exact id

def padStar (x : V) : G.neighborSet x ≃ (padded G κ).neighborSet (Sum.inl x) :=
  Equiv.ofBijective (fun y => ⟨Sum.inl y.val,y.property⟩)
    ⟨fun _ _ he => Subtype.ext (Sum.inl.inj (congrArg Subtype.val he)),by
      rintro ⟨(y|y),hy⟩
      · exact ⟨⟨y,hy⟩,rfl⟩
      · exact hy.elim⟩

theorem padIn_valency : PreservesValency G (padded G κ) (padIn G κ) :=
  fun x => Cardinal.mk_congr (padStar G κ x)

theorem pad_cap (hκ : ℵ₀ ≤ κ) (hd : ∀ x, valency G x < κ) (x : Pad (V := V) κ) :
    valency (padded G κ) x < κ := by
  rcases x with (x|x)
  · exact (padIn_valency G κ x).symm.trans_lt (hd x)
  · have : IsEmpty ((padded G κ).neighborSet (.inr x)) := by
      constructor
      rintro ⟨(y|y),h⟩ <;> exact h.elim
    unfold valency
    rw [Cardinal.mk_eq_zero]
    exact Cardinal.aleph0_pos.trans_le hκ

theorem pad_card (hκ : ℵ₀ ≤ κ) (hV : Cardinal.mk V ≤ κ) :
    Cardinal.mk (Pad (V := V) κ) = κ := by
  have hB : Cardinal.mk (ULift.{u} Bool) ≤ κ := by
    simpa using (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hκ
  have hD : Cardinal.mk (κ.out ⊕ ULift.{u} Bool) = κ := by
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_out,Cardinal.add_eq_max hκ,max_eq_left hB]
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,hD,Cardinal.add_eq_max' hκ,max_eq_right hV]

end Padding

def bankFiber {J : Type u} {L : J → Type u} {j : J} (p : Σ i,L i)
    (h : p.1 = j) : L j := h ▸ p.2

theorem bankFiber_pack {J : Type u} {L : J → Type u} {j : J} (p : Σ i,L i)
    (h : p.1 = j) : p = ⟨j,bankFiber p h⟩ := by
  obtain ⟨i,l⟩ := p
  cases h
  rfl

theorem singular_placement {X : Type u} {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (hX : Cardinal.mk X ≤ κ) (a b : X) (hne : a ≠ b) :
    ∃ (A : Type u) (m : X → A),
      Cardinal.mk A < κ ∧ (∀ i, Cardinal.mk {x : X // m x = i} < κ) ∧ m a ≠ m b := by
  classical
  obtain ⟨J,L,hJ,hL,hSum⟩ :=
    BlockIncidence.InternalSparse.SparseConnector.singular_leaf_bank hκ
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp (show
      Cardinal.lift.{u} (Cardinal.mk X) ≤ Cardinal.lift.{u} (Cardinal.mk (Σ j : J,L j)) by
    simpa only [Cardinal.lift_id] using hX.trans_eq hSum.symm)
  let A := J ⊕ ULift.{u} Bool
  let m (x : X) : A := if x = a then .inr (ULift.up false)
    else if x = b then .inr (ULift.up true) else .inl (f x).1
  have hBool : Cardinal.mk (ULift.{u} Bool) < κ := by
    simpa using (Cardinal.natCast_lt_aleph0 (n := 2)).trans_le hκ.aleph0_le
  refine ⟨A,m,?_ ,?_,?_⟩
  · dsimp [A]
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hκ.aleph0_le hJ hBool
  · rintro (j|c)
    · have he (x : {x : X // m x = Sum.inl j}) : (f x.val).1 = j := by
        have hx := x.property
        by_cases ha : x.val = a <;> by_cases hb : x.val = b <;>
          simp [m,ha,hb,hne.symm] at hx
        exact Sum.inl.inj hx
      refine (Cardinal.mk_le_of_injective
        (f := fun x : {x : X // m x = Sum.inl j} => bankFiber (f x.val) (he x)) ?_).trans_lt (hL j)
      intro x y hh
      apply Subtype.ext
      apply f.injective
      exact (bankFiber_pack (f x.val) (he x)).trans
        ((congrArg (Sigma.mk j) hh).trans (bankFiber_pack (f y.val) (he y)).symm)
    · have hsrc (x : {x : X // m x = Sum.inr c}) :
          x.val = (if c.down then b else a) := by
        have hx := x.property
        by_cases ha : x.val = a <;> by_cases hb : x.val = b
        · exact (hne (ha.symm.trans hb)).elim
        · simp only [m,ha,ite_true] at hx
          have hc : c.down = false := (congrArg ULift.down (Sum.inr.inj hx)).symm
          simp [hc,ha]
        · simp only [m,hb,hne.symm,ite_false,ite_true] at hx
          have hc : c.down = true := (congrArg ULift.down (Sum.inr.inj hx)).symm
          simp [hc,hb]
        · simp [m,ha,hb] at hx
      have hcard : Cardinal.mk {x : X // m x = Sum.inr c} ≤ Cardinal.mk (ULift.{u} Unit) :=
        Cardinal.mk_le_of_injective
          (f := fun _ : {x : X // m x = Sum.inr c} => ULift.up ())
          (fun x y _ => Subtype.ext ((hsrc x).trans (hsrc y).symm))
      exact (hcard.trans_eq (by simp)).trans_lt (Cardinal.one_lt_aleph0.trans_le hκ.aleph0_le)
  · simp [m,hne.symm]
    intro h
    exact Bool.false_ne_true (congrArg ULift.down (Sum.inr.inj h))

open BlockIncidence.InternalSparse.PairedSparse

theorem diam_of_iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.diam = G.diam := by
  unfold SimpleGraph.diam
  congr 1
  rw [SimpleGraph.ediam_eq_iSup_iSup_edist,SimpleGraph.ediam_eq_iSup_iSup_edist,
    ← e.surjective.iSup_comp (fun x => ⨆ y, H.edist x y)]
  apply iSup_congr
  intro x
  rw [← e.surjective.iSup_comp (H.edist (e x))]
  exact iSup_congr (iso_edist e x)

abbrev RadiusGuest (κ : Cardinal.{u}) := {G : CappedGraph κ //
    Cardinal.mk G.val.verts = κ ∧ G.val.graph.Connected ∧ BipartiteWitness G.val.graph ∧
      G.val.graph.radius = 3 ∧ G.val.graph.diam = 4}

def RadiusTestCover (κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : RadiusGuest κ) (H : GraphCode κ) => UnrootedValMode false G.val.val H) q

theorem polePair_card {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (Y : GraphCode κ) :
    Cardinal.mk (Y.verts × Y.verts) ≤ κ := by
  simp only [Cardinal.mk_prod,Cardinal.lift_id]
  exact (mul_le_mul' Y.cardVertsLe Y.cardVertsLe).trans_eq (Cardinal.mul_eq_self hκ)

def decodePool {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (Y : GraphCode κ) : CappedGraph κ :=
  poolHost hκ (fun p : Y.verts × Y.verts => decodeCapped hκ Y p.1 p.2) (polePair_card hκ Y)

/-- The geometry and degree read-back are packaged for every capped input.
On the return path the host of the test is unconstrained except in size. -/
theorem radius_pack {κ : Cardinal.{u}} (hκ : κ.IsSingular) (X : CappedGraph κ) :
    ∃ T : RadiusGuest κ, ∀ H : GraphCode κ, UnrootedValMode false T.val.val H →
      UnrootedValMode false X.val (decodePool hκ.aleph0_le H).val := by
  let G := X.val.graph
  let K := padded G κ
  have hkSize : Cardinal.mk (Pad (V := X.val.verts) κ) = κ := pad_card κ hκ.aleph0_le X.val.cardVertsLe
  have hkCap := pad_cap G κ hκ.aleph0_le X.property
  let a := reserved (V := X.val.verts) κ false
  let b := reserved (V := X.val.verts) κ true
  have hab : a ≠ b := reserved_ne κ
  have hab' : (Sum.inl a : Payload K) ≠ Sum.inl b := fun h => hab (Sum.inl.inj h)
  obtain ⟨A,place,hA,hp,hsep⟩ :=
    singular_placement hκ (payload_card K hκ.aleph0_le hkSize.le) _ _ hab'
  let F := frame K place
  have hFsize : Cardinal.mk (Frame (A := A) K) = κ := frame_card K hκ.aleph0_le hA hkSize
  have hFcap := frame_cap K place hκ.aleph0_le hA hkCap hp
  let T := GraphCode.ofGraph F hFsize.le
  let e : F ≃g T.graph := GraphCode.normalIso F hFsize.le
  have hTcap (x : T.verts) : valency T.graph x < κ := by
    rw [valency_iso e.symm]
    exact hFcap _
  refine ⟨⟨⟨T,hTcap⟩,(Cardinal.mk_congr e.toEquiv).symm.trans hFsize,
    SimpleGraph.Connected.map e.toHom e.surjective (frame_connected K place),
    BipartiteWitness.ofIso e (frame_bipartite K place),
    (iso_radius e).trans (frame_radius K place hkSize hFcap),
    (diam_of_iso e).trans
      (frame_diam_of_two_leaves K place a b hab (reserved_isolated G κ false) (reserved_isolated G κ true) hsep)⟩,
    ?_⟩
  rintro H ⟨f,hf,_⟩
  let g : F ↪g H.graph := f.comp e.toEmbedding
  have hg : PreservesValency F H.graph g := fun x => (valency_iso e x).trans (hf (e x))
  let p := PoleL K place g
  let q := PoleR K place g
  let d := decoded H.graph κ p q
  let hcard := decoded_card H.graph κ p q hκ.aleph0_le H.cardVertsLe
  let de := GraphCode.normalIso d hcard
  have hr : UnrootedValMode false X.val (decodeCapped hκ.aleph0_le H p q).val := by
    let f₀ := padIn G κ
    let f₁ := readEmbedding K place g hg hκ.aleph0_le hkCap
    refine ⟨de.toEmbedding.comp (f₁.comp f₀),?_,fun hn => Bool.noConfusion hn⟩
    intro x
    exact (padIn_valency G κ x).trans
      ((read_valency K place g hg hκ.aleph0_le hkCap (f₀ x)).trans (valency_iso de (f₁ (f₀ x))))
  exact unrootedValMode_trans hr
    (intoPoolHost hκ.aleph0_le
      (fun t : H.verts × H.verts => decodeCapped hκ.aleph0_le H t.1 t.2)
      (polePair_card hκ.aleph0_le H) false (p,q))

/-- Theorem 17.6.2 (uni:val:radius). For every singular κ the size-κ
bipartite, radius-three, diameter-four test has the exact ordinary capped
valency-covering number, even though its hosts may have arbitrary degrees. -/
theorem uni_val_radius {κ : Cardinal.{u}} (hκ : κ.IsSingular) (q : Cardinal.{u}) :
    RadiusTestCover κ q ↔ ambientValencyNumber κ ≤ q := by
  constructor
  · intro h
    have hc : OrdinaryValencyCover κ q := by
      exact cofinalAt_of_coding
        (fun X : CappedGraph κ => (radius_pack hκ X).choose)
        (decodePool hκ.aleph0_le)
        (fun X H hm => (radius_pack hκ X).choose_spec H hm) q h
    exact csInf_le (OrderBot.bddBelow _) hc
  · intro h
    obtain ⟨F,hF,hCover⟩ := ambientValency_at_number κ
    obtain ⟨P,hP,hCov⟩ := cofinalAt_of_coding (fun X : RadiusGuest κ => X.val)
      (fun H : CappedGraph κ => H.val) (fun _ _ hl => hl)
      (ambientValencyNumber κ) ⟨F,hF,hCover⟩
    exact ⟨P,hP.trans h,hCov⟩

#print axioms radius_pack
#print axioms uni_val_radius

#print axioms decoded_valency_le_slots
#print axioms decoded_valency_lt
#print axioms decodeCapped
#print axioms read_valency

end
end IU.Root.RadiusTest
