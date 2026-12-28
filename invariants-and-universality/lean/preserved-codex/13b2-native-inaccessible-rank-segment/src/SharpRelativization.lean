import CohenModel
set_option autoImplicit false
set_option warningAsError true
open IU16410
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Shift-and-rename variables in the exact membership syntax used by
the internal forcing model. -/
def sharpRename (r : Nat → Nat) : Formula → Formula
  | .eq i j => .eq (r i) (r j)
  | .mem i j => .mem (r i) (r j)
  | .bot => .bot
  | .imp p q => .imp (sharpRename r p) (sharpRename r q)
  | .all p => .all (sharpRename (push 0 (fun i => r i + 1)) p)

theorem sharp_rename {X : Type} (e : X → X → Prop) (p : Formula)
    (r : Nat → Nat) (s : Nat → X) :
    (sharpRename r p).holds e s ↔ p.holds e (s ∘ r) := by
  induction p generalizing r s with
  | eq _ _ | mem _ _ | bot => rfl
  | imp f g hf hg =>
    exact imp_congr (hf _ _) (hg _ _)
  | all p ih =>
    have eq (x : X) : push x s ∘ push 0 (fun i => r i + 1) =
        push x (s ∘ r) := by
      funext n
      cases n <;> rfl
    constructor
    · intro H x
      have h := (ih _ (push x s)).mp (H x)
      rwa [eq] at h
    · intro H x
      apply (ih _ (push x s)).mpr
      rw [eq]
      exact H x

/-- Relativize quantifiers to a class defined by one actual membership
formula `d`, whose free slots are the object and one fixed parameter.
This constructs syntax; it does not posit a satisfaction predicate. -/
def sharpRelativize (d : Formula) (k : Nat) : Formula → Formula
  | .eq i j => .eq i j
  | .mem i j => .mem i j
  | .bot => .bot
  | .imp p q => .imp (sharpRelativize d k p) (sharpRelativize d k q)
  | .all p => .all (.imp (sharpRename (push 0 (fun _ => k+1)) d)
      (sharpRelativize d (k+1) p))

def sharpClassSat {X : Type} (e : X → X → Prop) (C : X → Prop)
    (s : Nat → X) : Formula → Prop
  | .eq i j => s i = s j
  | .mem i j => e (s i) (s j)
  | .bot => False
  | .imp p q => sharpClassSat e C s p → sharpClassSat e C s q
  | .all p => ∀ x, C x → sharpClassSat e C (push x s) p

theorem sharp_relativize {X : Type} (e : X → X → Prop) (d p : Formula)
    (k : Nat) (s : Nat → X) :
    (sharpRelativize d k p).holds e s ↔
      sharpClassSat e (fun x => d.holds e (push x (fun _ => s k))) s p := by
  induction p generalizing k s with
  | eq _ _ | mem _ _ | bot => rfl
  | imp p q hp hq => exact imp_congr (hp _ _) (hq _ _)
  | all p ih =>
    have e' (x : X) : push x s ∘ push 0 (fun _ => k+1) =
        push x (fun _ => s k) := by
      funext n; cases n <;> rfl
    constructor
    · intro H x c
      apply (ih (k+1) (push x s)).mp
      apply H x
      apply (sharp_rename e d _ _).mpr
      rwa [e']
    · intro H x c
      apply (ih (k+1) (push x s)).mpr
      apply H x
      have v := (sharp_rename e d _ _).mp c
      rwa [e'] at v

/-- Full type preservation descends to the class defined from the same
marked extension parameter, by using the actual relocated formula. -/
theorem sharp_class_type {X : Type} (e : X → X → Prop)
    (d : Formula) (k : Nat) (s t : Nat → X)
    (same_parameter : s k = t k)
    (type : ∀ φ : Formula, φ.holds e s ↔ φ.holds e t) (φ : Formula) :
    sharpClassSat e (fun x => d.holds e (push x (fun _ => s k))) s φ ↔
      sharpClassSat e (fun x => d.holds e (push x (fun _ => s k))) t φ := by
  rw [← sharp_relativize e d φ k s, same_parameter]
  exact (type (sharpRelativize d k φ)).trans (sharp_relativize e d φ k t)

end IU13B2.Dyadic.InternalTree.Loom
