import CohenInternal.Tuple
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

def Draw (W : Real M) (i : N M) (P : Real M → Prop) :=
  (bit W i = 1 → ∀ k, Thin (fun r => ¬P r) k) ∧
  (bit W i ≠ 1 → ∃ B : Real M, Dense B ∧ ∀ g, AllOpen B g → P g)

theorem Draw.mono (h : Draw W i P₁) (t : ∀ r, P₁ r → Q₁ r) : Draw W i Q₁ := by
  refine ⟨fun e k => (h.1 e k).sub fun r b w => b (t r w),fun e => ?_⟩
  obtain ⟨U,a,z⟩ := h.2 e
  exact ⟨U,a,fun r u => t r (z r u)⟩

/-- H codes the internally finite sequence of acceptable tuples at each
depth. Every good parent has a full section of good children for that letter.
The first letter is outermost. See full_succ for the exact nesting law. -/
def Full (W : Real M) (n : N M) (E : M.obj → Prop) :=
  ∃ H : M.obj, M.mem M.empty (cut H (0 : N M)) ∧
    (∀ i, i < n → ∀ T, M.mem T (cut H i) →
      Draw W i (fun r => M.mem (push T i r) (cut H (S i)))) ∧
    ∀ T, M.mem T (cut H n) → E T

theorem Full.mono (u : Full W n E) (k : ∀ T, E T → E' T) : Full W n E' := by
  obtain ⟨H,a,b,c⟩ := u
  exact ⟨H,a,b,fun T h => k T (c T h)⟩

theorem full_zero (W : Real M) (E : M.obj → Prop) : Full W 0 E ↔ E M.empty := by
  constructor
  · rintro ⟨H,h,_,b⟩
    exact b _ h
  intro e
  obtain ⟨H,t⟩ := seq_exists M (f:=fun _ => M.pair M.empty M.empty) (V.const _)
  refine ⟨H,?_,fun i l => (lt0 _ l).elim,fun T b => ?_⟩
  · rw [cut,t];exact (M.pair_spec _ _ _).mpr (.inl rfl)
  rw [cut,t,M.pair_spec] at b
  rcases b with rfl|rfl <;> exact e

theorem Full.before (u : Full W (S n) E) :
    Full W n (fun T => Draw W n (fun r => E (push T n r))) := by
  obtain ⟨H,a,b,c⟩ := u
  exact ⟨H,a,fun i h => b i (tll h (.inr (next _))),
    fun T v => (b _ (next n) T v).mono fun _ h => c _ h⟩

theorem Full.extend (u : Full W n (fun T => Draw W n (fun r => E (push T n r))))
    (d : D (base M) E) : Full W (S n) E := by
  obtain ⟨H,a,b,c⟩ := u
  obtain ⟨Y,y⟩ := sep (Nodes M) d
  let f := fun i => if i = S n then Y else cut H i
  let k := Num.norm (V.root M)
  obtain ⟨F,g⟩ := seq_exists M (f:=f) (V.ite (k.eq (Num.const _)) (V.const _) (cutD (V.const _) k))
  have old (i) (h : i ≤ n) : cut F i = cut H i := by
    rw [cut,g]
    exact ite_eq_right (ne_of_lt (ltS.mpr h))
  have last : cut F (S n) = Y := by rw [cut,g];exact ite_eq_left rfl
  refine ⟨F,by rw [old _ (zle _)];exact a,?_,?_⟩
  · intro i l T h
    rw [old i (ltS.mp l)] at h
    rcases ltS.mp l with rfl|v
    · rw [last]
      exact (c T h).mono fun r z => (y _).mpr ⟨push_bound _ _ _,z⟩
    rw [old _ (Sle.mpr v)]
    exact b _ v _ h
  intro T t
  rw [last,y] at t
  exact t.2

theorem full_succ (W : Real M) (n : N M) (d : D (base M) E) :
    Full W (S n) E ↔ Full W n (fun T => Draw W n (fun r => E (push T n r))) :=
  ⟨Full.before,fun h => h.extend d⟩

theorem full_one (W : Real M) (d : D (base M) E) :
    Full W 1 E ↔ Draw W 0 (fun r => E (push M.empty 0 r)) :=
  (full_succ W 0 d).trans (full_zero W _)

end CohenWords.Internal
