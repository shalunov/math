import SharpRelativization
set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom
open IU16410

/-- Literal membership domain of one internal set in the ordinary model.
The host subtype makes no assertion of external well-foundedness. -/
def UpperDomain (V : ZFCModel.{0}) (D : V.obj) := {x : V.obj // V.mem x D}

namespace UpperDomain
variable {V : ZFCModel.{0}} {D : V.obj}

def rel (x y : UpperDomain V D) : Prop := V.mem x.val y.val

theorem holds_subtype (p : Formula) (s : Nat → UpperDomain V D) :
    p.holds rel s ↔ sharpClassSat V.mem (fun x => V.mem x D) (fun i => (s i).val) p := by
  induction p generalizing s with
  | eq i j => exact ⟨fun h => congrArg Subtype.val h, Subtype.ext⟩
  | mem i j => rfl
  | bot => rfl
  | imp p q hp hq => exact imp_congr (hp s) (hq s)
  | all p ih =>
    have push_val (x : UpperDomain V D) :
        (fun i => (push x s i).val) = push x.val (fun i => (s i).val) := by
      funext i
      cases i <;> rfl
    constructor
    · intro h x hx
      have r := (ih (push ⟨x, hx⟩ s)).mp (h ⟨x, hx⟩)
      simpa only [push_val ⟨x, hx⟩] using r
    · intro h x
      refine (ih (push x s)).mpr ?_
      rw [push_val]
      exact h x.val x.property

theorem ext (trans : V.isTrans D) (x y : UpperDomain V D)
    (h : ∀ z, rel z x ↔ rel z y) : x = y := by
  apply Subtype.ext
  apply V.laws.ext
  intro z
  exact ⟨fun hz => (h ⟨z, trans _ x.property _ hz⟩).mp hz,
    fun hz => (h ⟨z, trans _ y.property _ hz⟩).mpr hz⟩

theorem foundation (empty : V.mem V.empty D) (a : UpperDomain V D)
    (trans : V.isTrans D) (ne : a ≠ ⟨V.empty, empty⟩) :
    ∃ b, rel b a ∧ ∀ x, rel x b → ¬ rel x a := by
  obtain ⟨b, hb, hb'⟩ := V.laws.foundation a.val (fun h => ne (Subtype.ext h))
  exact ⟨⟨b, trans _ a.property _ hb⟩, hb, fun x => hb' x.val⟩

theorem separation
    (subset_in : ∀ a, V.mem a D → ∀ b, V.sub b a → V.mem b D)
    (p : Formula) (s : Nat → UpperDomain V D) (a : UpperDomain V D) :
    ∃ b : UpperDomain V D, ∀ x : UpperDomain V D, rel x b ↔
      rel x a ∧ p.holds rel (push x s) := by
  let lift : Nat → Nat := push 0 (fun n => n+2)
  let r : Formula := sharpRelativize (.mem 0 1) 1 (sharpRename lift p)
  let s' : Nat → V.obj := push D (fun n => (s n).val)
  have equiv (x : UpperDomain V D) :
      r.holds V.mem (push x.val s') ↔ p.holds rel (push x s) := by
    have ass : (fun i => (push x s i).val) = (push x.val s') ∘ lift := by
      funext i
      cases i <;> rfl
    have pred : (fun y => Formula.holds V.mem
        (push y (fun _ => push x.val s' 1)) (.mem 0 1)) = (fun y => V.mem y D) := rfl
    have eval (q : Formula) (v : Nat → V.obj) :
        sharpClassSat V.mem (fun y => V.mem y D) v (sharpRename lift q) ↔
        sharpClassSat V.mem (fun y => V.mem y D) (v ∘ lift) q := by
      have all (q : Formula) (f : Nat → Nat) (v : Nat → V.obj) :
          sharpClassSat V.mem (fun y => V.mem y D) v (sharpRename f q) ↔
          sharpClassSat V.mem (fun y => V.mem y D) (v ∘ f) q := by
        induction q generalizing f v with
        | eq _ _ | mem _ _ | bot => rfl
        | imp p q hp hq => exact imp_congr (hp _ _) (hq _ _)
        | all u ih =>
          have e (y : V.obj) :
              push y v ∘ push 0 (fun i => f i + 1) = push y (v ∘ f) := by
            funext i
            cases i <;> rfl
          constructor
          · intro h y m
            have k := (ih _ _).mp (h y m)
            rwa [e y] at k
          · intro h y m
            apply (ih _ _).mpr
            rw [e y]
            exact h y m
      exact all q lift v
    have w := sharp_relativize V.mem (.mem 0 1) (sharpRename lift p) 1 (push x.val s')
    rw [pred] at w
    exact w.trans ((eval p _).trans ((ass ▸ holds_subtype p (push x s)).symm))
  obtain ⟨b, hb⟩ := V.laws.separation r s' a.val
  have bin : V.mem b D := subset_in _ a.property _ (fun x h => ((hb x).mp h).1)
  exact ⟨⟨b, bin⟩, fun x => (hb x.val).trans (and_congr Iff.rfl (equiv x))⟩

/-- For a genuinely bounded range, ambient Separation constructs the
replacement set in the literal rank domain; the range bound, not this
syntax/subtype transfer, remains to be supplied by rank regularity. -/
theorem bounded_replacement
    (subset_in : ∀ a, V.mem a D → ∀ b, V.sub b a → V.mem b D)
    (p : Formula) (s : Nat → UpperDomain V D) (a c : UpperDomain V D)
    (bounded : ∀ x y : UpperDomain V D, rel x a →
      p.holds rel (push y (push x s)) → rel y c) :
    ∃ b : UpperDomain V D, ∀ y : UpperDomain V D, rel y b ↔
      ∃ x : UpperDomain V D, rel x a ∧ p.holds rel (push y (push x s)) := by
  let ex : Formula :=
    .imp (.all (.imp (.mem 0 2) (.imp (sharpRename
      (push 1 (push 0 (fun i => i+3))) p) .bot))) .bot
  let s' : Nat → UpperDomain V D := push a s
  obtain ⟨b, hb⟩ := separation subset_in ex s' c
  refine ⟨b, fun y => ?_⟩
  have eq (x : UpperDomain V D) :
      (push x (push y s')) ∘ push 1 (push 0 (fun i => i+3)) =
        push y (push x s) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  have iff : ex.holds rel (push y s') ↔ ∃ x : UpperDomain V D,
      rel x a ∧ p.holds rel (push y (push x s)) := by
    classical
    change (¬ ∀ x : UpperDomain V D,
      rel x a → ¬ (sharpRename (push 1 (push 0 (fun i => i+3))) p).holds
        rel (push x (push y s'))) ↔ _
    have rename (x : UpperDomain V D) :
        (sharpRename (push 1 (push 0 (fun i => i+3))) p).holds
            rel (push x (push y s')) ↔ p.holds rel (push y (push x s)) := by
      rw [sharp_rename, eq x]
    constructor
    · intro h
      exact Classical.byContradiction (fun n =>
        h (fun x hx hr => n ⟨x, hx, (rename x).mp hr⟩))
    · rintro ⟨x, hx, hpx⟩ h
      exact h x hx ((rename x).mpr hpx)
  exact (hb y).trans ((and_congr Iff.rfl iff).trans
    ⟨fun h => h.2, fun ⟨x, hx, hp⟩ => ⟨bounded x y hx hp, x, hx, hp⟩⟩)

/-- Ordinals in the literal rank cut are exactly the ambient ordinals
which are elements of that cut, without identifying external ordinal types. -/
theorem ordinal_iff (trans : V.isTrans D) (a : UpperDomain V D) :
    ((∀ x y, rel x a → rel y x → rel y a) ∧
      (∀ x, rel x a → ∀ y z, rel y x → rel z y → rel z x) ∧
      (∀ x y, rel x a → rel y a → x = y ∨ rel x y ∨ rel y x)) ↔
    V.Ordinal a.val := by
  constructor
  · rintro ⟨ht, et, lin⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy
      exact ht ⟨x, trans _ a.property _ hx⟩
        ⟨y, trans _ (trans _ a.property _ hx) _ hy⟩ hx hy
    · intro x hx y hy z hz
      exact et ⟨x, trans _ a.property _ hx⟩ hx
        ⟨y, trans _ (trans _ a.property _ hx) _ hy⟩
        ⟨z, trans _ (trans _ (trans _ a.property _ hx) _ hy) _ hz⟩ hy hz
    · intro x y hx hy
      rcases lin ⟨x, trans _ a.property _ hx⟩ ⟨y, trans _ a.property _ hy⟩ hx hy with e | e | e
      · exact Or.inl (congrArg Subtype.val e)
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
  · rintro ⟨ht, et, lin⟩
    exact ⟨fun x y hx hy => ht x.val hx y.val hy,
      fun x hx y z hy hz => et x.val hx y.val hy z.val hz,
      fun x y hx hy => (lin x.val y.val hx hy).imp Subtype.ext id⟩

end UpperDomain
end IU13B2.Dyadic.InternalTree.Loom

