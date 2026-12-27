import IU4102SlotTranslation
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def pairOffset : Nat → Nat
  | 0 => 0
  | 1 => 2
  | n+2 => n+3

theorem codedGraph (H : ZF V) {A T : V → Prop} (dom : internal A)
    (P : V → V → Prop) (p : F) (s : Nat → V)
    (read : ∀ x y, sat p (push y (push x s)) ↔ P x y)
    (test : ∀ x, A x → ∃ y, T y ∧ ∀ z, P x z ↔ z = y) :
    ∃ f, graph f A T ∧ ∀ x y, val f x y ↔ A x ∧ P x y := by
  refine makeGraph H dom P (ex (both (pairF 1 2 0) (reindex pairOffset p))) s ?_ ?_ ?_
  · intro x z
    rw [exS]
    refine exists_congr fun y => ?_
    rw [andS,pairS]
    exact and_congr Iff.rfl ((reindexSat p pairOffset _ (push y (push x s))
      (by intro n; cases n with
          | zero => rfl
          | succ n => cases n <;> rfl)).trans (read x y))
  · intro x y ax py
    obtain ⟨z,tz,e⟩ := test x ax
    exact ((e y).mp py).symm ▸ tz
  · intro x ax
    obtain ⟨z,_,e⟩ := test x ax
    exact ⟨z,e⟩

def bankOffset : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | n+3 => n+5

theorem codedBank (H : ZF V) {Z w : V} {T : V → Prop}
    (P : V → V → V → Prop) (p : F) (s : Nat → V)
    (read : ∀ D k y, sat p (push y (push k (push D s))) ↔ P D k y)
    (test : ∀ D k, D ∈ Z → k ∈ w → ∃ y, T y ∧ ∀ z, P D k z ↔ z = y) :
    ∃ f, graph f (el Z) (fun g => graph g (el w) T) ∧
      ∀ D g k y, val f D g → val g k y → P D k y := by
  let entry := fun D g => fam g (el w) ∧ ∀ k y, val g k y ↔ k ∈ w ∧ P D k y
  let formula := both (rankFamF 2 0) (.all (.all (iffF (valF 2 1 0)
    (both (.mem 1 4) (reindex bankOffset p)))))
  have exact' (D g : V) : sat formula (push g (push D (push w s))) ↔ entry D g := by
    simp only [formula,entry,andS,rankFamS,sat,iffS,valS,push]
    refine and_congr_right fun _ => forall_congr' fun k => forall_congr' fun y =>
      iff_congr Iff.rfl (and_congr Iff.rfl ?_)
    refine (reindexSat p bankOffset _ (push y (push k (push D s))) ?_).trans (read D k y)
    intro n
    rcases n with _|_|_|n <;> rfl
  have get (D : V) (dz : D ∈ Z) : ∃ g, graph g (el w) T ∧ ∀ h, entry D h ↔ h = g := by
    obtain ⟨g,gg,eg⟩ := codedGraph (A := el w) (T := T) H ⟨w,fun _ => Iff.rfl⟩ (P D) p (push D s)
      (read D) (fun k kw => test D k dz kw)
    have fg : fam g (el w) := retype gg fun _ _ _ => trivial
    exact ⟨g,gg,fun h => ⟨fun t => graphValUnique H t.1 fg fun k y =>
      (t.2 k y).trans (eg k y).symm,fun e => e.symm ▸ (show entry D g from ⟨fg,eg⟩)⟩⟩
  obtain ⟨f,gf,ef⟩ := codedGraph (A := el Z) H ⟨Z,fun _ => Iff.rfl⟩ entry formula (push w s) exact' get
  exact ⟨f,gf,fun D g k y dg ky => ((((ef D g).mp dg).2.2 k y).mp ky).2⟩

end IU4102.Native
