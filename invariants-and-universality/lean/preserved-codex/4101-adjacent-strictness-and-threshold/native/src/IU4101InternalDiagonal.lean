import IU4103Graphs
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4101InternalDiagonal
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

theorem no_power_surjection (H : ZF V) {a f : V}
    (g : graph f (el a) (fun b => sub b a)) :
    ¬ (∀ b : V, sub b a → ∃ x, val f x b) := by
  intro onto
  obtain ⟨d,hd⟩ := sep H a (fun x => ∃ b, val f x b ∧ x ∉ b)
    (ex (both (valF 2 1 0) (.imp (.mem 1 0) .bot))) (fun _ => f)
    (by intros; simp only [exS, andS, valS, sat, push])
  have sd : sub d a := fun x hx => ((hd x).mp hx).1
  obtain ⟨x,hx⟩ := onto d sd
  have ax : x ∈ a := (typed g hx).1
  have cases : x ∈ d ↔ x ∉ d := by
    refine ⟨?_,fun h => (hd x).mpr ⟨ax,d,hx,h⟩⟩
    intro h
    obtain ⟨_,b,v,e⟩ := (hd x).mp h
    exact (unique g v hx) ▸ e
  by_cases h : x ∈ d
  · exact cases.mp h h
  · exact h (cases.mpr h)

theorem no_power_embedding (H : ZF V) (a : V) :
    ¬ emb (fun b => sub b a) (el a) := by
  rintro ⟨f,g,inj⟩
  let R (x y : V) : Prop := val f y x ∨ (¬ ∃ b, val f b x) ∧ y = a
  have fa (x : V) (_ : x ∈ a) : ∃ y, ∀ z, R x z ↔ z = y := by
    by_cases k : ∃ b, val f b x
    · obtain ⟨b,k⟩ := k
      refine ⟨b,fun _ => ?_⟩
      exact ⟨fun h => h.elim (fun h' => inj _ _ _ h' k)
        (fun h' => (h'.1 ⟨_,k⟩).elim),fun e => .inl (e.symm ▸ k)⟩
    · exact ⟨a,fun _ => ⟨fun h => h.elim (fun h' => (k ⟨_,h'⟩).elim) And.right,
        fun e => .inr ⟨k,e⟩⟩⟩
  obtain ⟨k,hk,read⟩ := makeGraph (A := el a) (B := fun b => sub b a) H
    ⟨a,fun _ => Iff.rfl⟩ R
    (ex (both (pairF 1 2 0) (alt (valF 3 0 2)
      (both (.imp (ex (valF 4 0 3)) .bot) (.eq 0 4)))))
    (push f fun _ => a)
    (by intros; simp only [R, exS, andS, orS, pairS, valS, sat, push])
    (fun _ _ _ h => h.elim (fun h' => (typed g h').1)
      (fun h' => h'.2.symm ▸ fun _ t => t)) fa
  refine no_power_surjection H hk ?_
  intro b hb
  obtain ⟨x,v⟩ := total g hb
  exact ⟨x,(read _ _).mpr ⟨(typed g v).2,.inl v⟩⟩

end IU4101InternalDiagonal

