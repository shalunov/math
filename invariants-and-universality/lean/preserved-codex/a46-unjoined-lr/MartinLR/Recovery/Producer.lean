import MartinLR.Recovery.Family
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

open RR.Internal.Chart
variable {F : Real M → M.obj} {E : Real M}
variable {H : Real M → Prop} {o : AddressOrder M}
variable {g β C τ μ : Real M → Real M}

theorem decode_component (h : Region M H) (v : Field (fun x => (g x).v))
    (q : ∀ x, Decode H E o (g x) (β x) (C x) (τ x) (μ x))
    (π : Real M → Real M → Real M → Real M → Real M)
    (p : ∀ {Γ : Type u} {A : Ctx M Γ} {b B t m : Γ → Real M},
      RV A b → RV A B → RV A t → RV A m → RV A (fun z => π (b z) (B z) (t z) (m z))) :
    Field (fun x => (π (β x) (C x) (τ x) (μ x)).v) := by
  apply field_of_def
  intro Γ A x a
  apply V.spec (r:=fun z w => ∃ b B t m, Decode H E o (g (x z)) b B t m ∧ w = (π b B t m).v)
  · apply D.exR
    apply D.exR
    apply D.exR
    apply D.exR
    let b := (RV.view (V.last A.up)).up.up.up
    let B := (RV.view (V.last A.up.up)).up.up
    let t := (RV.view (V.last A.up.up.up)).up
    let m := RV.view (V.last A.up.up.up.up)
    have y : RV A (fun z => g (x z)) := v.graph a
    exact (decodeD E o h y.up.up.up.up.up b B t m).and
      ((V.last A).up.up.up.up.eq (p b B t m).v)
  intro z w
  obtain ⟨e,l,r⟩ := q (x z)
  constructor
  · rintro ⟨b,B,t,m,⟨u,j,k⟩,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := decode_unique (section_coordinates _ _ _ l)
      (section_coordinates _ _ _ j) (e.symm.trans u)
    rw [blocks_anti lex_anti o.antisymm _ _ (k.2 _ r.1) (r.2 _ k.1)]
  exact fun e₀ => ⟨_,_,_,_,q (x z),e₀⟩

structure Producer (F : Real M → M.obj) (o : AddressOrder M) (H : Real M → Prop)
    (E : Real M) (i : N M) (g β C τ μ : Real M → Real M) : Prop where
  closed : ∃ x, EffectivelyClosed x H
  events : Codes E
  selected : Selected (InCollection F (FitsFamily H E o) i) g
  bases : Field (fun x => (β x).v)
  charts : Field (fun x => (C x).v)
  shifts : Field (fun x => (τ x).v)
  minima : Field (fun x => (μ x).v)
  decode : ∀ x, Decode H E o (g x) (β x) (C x) (τ x) (μ x)
  random : ∀ x, MartinLof x (μ x)
  condition : ∀ x, ∃ r, F (g x) = degree r ∧ Inner (β x) (C x) (μ x) (τ x) r i

theorem produce (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (growth : OnCone (Raises F)) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness F y m (evenPart m))) :
    ∃ H E i g β C τ μ, Producer F o H E i g β C τ μ := by
  obtain ⟨H,E,i,g,⟨x,d⟩,u,v⟩ := select_events ad dc f growth o c
  have h (y) : ∃ b B t m, Decode H E o (g y) b B t m ∧ MartinLof y m ∧
      ∃ r, F (g y) = degree r ∧ Inner b B m t r i := by
    obtain ⟨r,z,b,B,t,m,a,p⟩ := v.member y
    have l := v.above y
    rw [a.1] at l
    exact ⟨b,B,t,m,a,random_down l p.2.1,r,z,p⟩
  let β := fun y => choose (h y)
  let C := fun y => choose (choose_spec (h y))
  let τ := fun y => choose (choose_spec (choose_spec (h y)))
  let μ := fun y => choose (choose_spec (choose_spec (choose_spec (h y))))
  have k := fun y => choose_spec (choose_spec (choose_spec (choose_spec (h y))))
  have e : ∀ y, Decode H E o (g y) (β y) (C y) (τ y) (μ y) := fun y => (k y).1
  have q := decode_component (ec_region d) v.field e
  exact ⟨H,E,i,g,β,C,τ,μ,⟨x,d⟩,u,v,q (fun b _ _ _ => b) (fun b _ _ _ => b),
    q (fun _ B _ _ => B) (fun _ B _ _ => B),q (fun _ _ t _ => t) (fun _ _ t _ => t),
    q (fun _ _ _ m => m) (fun _ _ _ m => m),e,fun y => (k y).2.1,fun y => (k y).2.2⟩

namespace Producer
variable (h : Producer F o H E i g β C τ μ)
include h

theorem coords (x : Real M) : Coordinates (C x) :=
  section_coordinates _ _ _ (h.decode x).2.1

theorem continuous (x : Real M) (n : N M) :
    ∃ k, ∀ y, Agree x y k → Agree (β x) (β y) n ∧ Refines n (C x) (C y) := by
  obtain ⟨k,q⟩ := decode_continuous (h.coords x) (β x) (τ x) n
  refine ⟨k,fun y u => q _ _ (τ y) (h.coords y) ?_⟩
  rw [←(h.decode x).1,←(h.decode y).1]
  exact h.selected.continuous u

theorem closed_family (x : Real M) (q : ¬Envelope (β x) (C x) H m) :
    ∃ k, ∀ y m', Agree x y k → Agree m m' k → ¬Envelope (β y) (C y) H m' := by
  obtain ⟨_,d⟩ := h.closed
  obtain ⟨k,u⟩ := selected_envelope h.selected (h.coords x) d (h.decode x).1 q
  exact ⟨k,fun y m' => u y _ _ _ m' (h.coords y) (h.decode y).1⟩

theorem rows (x : Real M) {a : Real M} (q : Raw (β x) (C x) m a j n s) :
    ∃ k, ∀ y m' a' s', Agree x y k → Agree m m' k → Agree a a' k → Agree s s' k →
      Raw (β y) (C y) m' a' j n s' := by
  obtain ⟨k,u⟩ := selected_open h.selected (h.coords x) (h.decode x).1 q
  exact ⟨k,fun y m' a' s' => u y _ _ _ m' a' s' (h.coords y) (h.decode y).1⟩

end Producer
end MartinLR.Recovery
