/-
Keep the two reduction indices and the one finite correction fixed.
Then a single program produces the finite lists using y, and a second
single program produces correct indices using J y. No constant need
be common to the whole cone. The count includes the empty string.
-/
import IU42Words

set_option autoImplicit false
noncomputable section
namespace IUA42

def Patch (e f c : ℕ) (x y : Tape) (b : ℕ → ℕ) : Prop :=
  Reads y e x ∧ (∀ n, b n ∈ phi x f n) ∧ ∀ n, Eligible x y n (b n + c)

/-- Simultaneity holds on the pieces used after cone bounding.
Even the sequence b may vary between instances of the fixed triple. -/
theorem fixed_triple (e f c : ℕ) :
    ∃ u v, ∀ x y b, Patch e f c x y b → ∀ n,
      phi y u n = Part.some (Encodable.encode (menu n (b n + c))) ∧
      (∃ p ∈ menu n (b n + c), Correct x y n p) ∧
      ∃ p, phi (J y) v n = Part.some p ∧ Correct x y n p := by
  let Z := {t : Tape × Tape × (ℕ → ℕ) // Patch e f c t.1 t.2.1 t.2.2}
  let X : Z → Tape := fun z => z.val.1
  let Y : Z → Tape := fun z => z.val.2.1
  let B : Z → ℕ → ℕ := fun z => z.val.2.2
  have he : ∀ z, Reads (Y z) e (X z) := fun z => z.property.1
  have hb : Uniform Y B :=
    (Uniform.evaluated (Y := X) (e := f) (f := B) (fun z => z.property.2.1)).transfer he
  have hl : Uniform Y fun z n => menu n (B z n + c) :=
    ((Uniform.pure .id).pair (hb.map (Primrec.nat_add.comp .id (.const c)))).map menu_pr
  obtain ⟨u,hu⟩ := (hl.map Primrec.encode).machine
  obtain ⟨r,hr,hs⟩ := Uniform.choice_family he
  obtain ⟨v,hv⟩ := (hr.comp ((Uniform.pure .id).pair hl.jump)).machine
  refine ⟨u,v,fun x y b h n => ?_⟩
  let z : Z := ⟨(x,y,b),h⟩
  have hp := (menu_correct x y n _).mp (h.2.2 n)
  exact ⟨hu z n,hp,_,hv z n,hs z n _ hp⟩

end IUA42
