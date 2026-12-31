import CohenInternal.Meeting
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

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

def Rich (W : Real M) (u i : N M) (P : Real M → Prop) :=
  (bit W i = 1 → Many (look u i) P) ∧ (bit W i ≠ 1 → Typical (look u i) P)

/-- Localized rows of prefixes. The final set is allowed to contain the
category or mixed suffix. The half bound is enough for this lemma. -/
def Rectangle (W : Real M) (n u : N M) (E : M.obj → Prop) :=
  ∃ H : M.obj, M.mem M.empty (cut H (0 : N M)) ∧
    (∀ i, i < n → ∀ T, M.mem T (cut H i) →
      Rich W u i (fun r => M.mem (push T i r) (cut H (S i)))) ∧
    ∀ T, M.mem T (cut H n) → E T

theorem Gate.meets (v : Gate W i j k) (a : OpenCode j e B) (b : Rich W (hi e) i P₁) :
    ∃ r, P₁ r ∧ OpenCode k e (join B r) := by
  by_cases u : bit W i = 1
  · obtain ⟨r,y,z⟩ := ((v.measure u e B).mp a).meets (b.1 u)
    exact ⟨r,z,y⟩
  have y := (v.category u e B).mp a
  simp only [code_iff] at y ⊢
  exact typical_meets _ _ y (b.2 u)

theorem rectangle_meets (h : Rectangle W n (hi e) E) (s : N M) (A : Real M)
    (g : ∀ i, i < n → Gate W i (look s i) (look s (S i))) (a : OpenCode (look s 0) e A) :
    ∃ T, E T ∧ OpenCode (look s n) e (bank A T n n) := by
  obtain ⟨H,b,y,d⟩ := h
  let P := fun i => i ≤ n → ∃ T, M.mem T (cut H i) ∧ OpenCode (look s i) e (bank A T n i)
  have w (i) : P i := by
    apply D.ind (r:=P) _ _ _ i
    · let j := Num.norm (V.root M)
      apply D.imp (j.le (Num.const n))
      apply D.ex
      let t := V.last (base M)
      exact (t.mem (cutD (V.const _) j.up)).and
        (openCodeD ((Num.const _).look j.up) (Num.const _) (banksD A n t j.up))
    · intro _
      exact ⟨_,b,by rw [bank_zero];exact a⟩
    intro i ih u
    have l := Sle.mp u
    obtain ⟨T,t,z⟩ := ih (.inr l)
    obtain ⟨r,v,p⟩ := (g _ l).meets z (y i l T t)
    refine ⟨_,v,?_⟩
    rw [bank_next _ _ l,bank_push _ _ _ (refl _) (.inr l),push_spec,ite_eq_left rfl]
    exact p
  obtain ⟨T,t,p⟩ := w n (refl n)
  exact ⟨T,d _ t,p⟩

theorem accepted_gates (h : Accepted W n p e A) :
    ∃ s : N M, (∀ B, OpenCode (look s n) e B ↔ Hits p (graph B) e) ∧
      (∀ i, i < n → Gate W i (look s i) (look s (S i))) ∧ OpenCode (look s 0) e A := by
  obtain ⟨s,u,g⟩ := compile_gates W n p
  obtain ⟨H,b,v⟩ := h
  obtain ⟨T,t,z⟩ := section_exists u g e
  exact ⟨s,u e,g,(z 0 A).mp ((sections_unique b t A).mp v)⟩

theorem EndsCL.gates {s : N M} (l : EndsCL W n U)
    (g : ∀ i, i < m → Gate U i (look s i) (look s (S i))) (a : n ≤ m) :
    ∀ i, i < n → Gate W i (look s i) (look s (S i)) := by
  intro i b
  have c := g i (tll b a)
  unfold Gate at c ⊢
  rw [l.1 i b] at c
  exact c

end CohenWords.Internal
