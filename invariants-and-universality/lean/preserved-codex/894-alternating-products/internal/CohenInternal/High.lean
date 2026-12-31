import CohenInternal.Relative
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

/-- Exact type consumed from FirstJump.Internal.Shifted.dense_cylinder,
with NearFull expanded as in its source. -/
def Density (M : Model.{u}) :=
  ∀ {P : Real M → Prop}, Region M P → Positive P → ∃ w, Relative99 P w

def HighDraw (W : Real M) (i w : N M) (P : Real M → Prop) :=
  (bit W i = 1 → Relative99 P w) ∧ (bit W i ≠ 1 → Typical w P)

theorem HighDraw.rich (u : HighDraw W i (look e i) P₁) : Rich W e i P₁ :=
  ⟨fun b => (u.1 b).many,u.2⟩

theorem Relative99.mono (v : Relative99 P₁ w) (u : ∀ r, P₁ r → Q₁ r) : Relative99 Q₁ w := by
  obtain ⟨U,k,b,h⟩ := v
  exact ⟨U,k,fun x g t => u _ (b x g t),h⟩

theorem Typical.mono (v : Typical w P₁) (u : ∀ r, P₁ r → Q₁ r) : Typical w Q₁ :=
  Usually.mono v fun x g t => u x (g t)

theorem HighDraw.mono (v : HighDraw W i w P₁) (u : ∀ r, P₁ r → Q₁ r) : HighDraw W i w Q₁ :=
  ⟨fun e => (v.1 e).mono u, fun e => (v.2 e).mono u⟩

theorem local_draw_at (ad : AD M) (den : bit W i = 1 → Density M) (c : Region M P₁)
    (d : ¬Draw W i (fun r => ¬P₁ r)) : ∃ w, HighDraw W i w P₁ := by
  by_cases b : bit W i = 1
  · have v : Positive P₁ := not_forall.mp fun y =>
      d ⟨fun _ k => (y k).sub (fun _ u => not_not.mp u),fun g => (g b).elim⟩
    obtain ⟨w,t⟩ := den b c v
    exact ⟨w,fun _ => t,fun g => (g b).elim⟩
  obtain ⟨w,t⟩ := category_local ad c fun g => d ⟨fun v => (b v).elim,fun _ => g⟩
  exact ⟨w,fun v => (b v).elim,fun _ => t⟩

theorem local_draw (ad : AD M) (den : Density M) (c : Region M P₁)
    (d : ¬Draw W i (fun r => ¬P₁ r)) : ∃ w, HighDraw W i w P₁ :=
  local_draw_at ad (fun _ => den) c d

def High (W : Real M) (n u : N M) (E : M.obj → Prop) :=
  ∃ H : M.obj, M.mem M.empty (cut H (0 : N M)) ∧
    (∀ i, i < n → ∀ T, M.mem T (cut H i) →
      HighDraw W i (look u i) (fun r => M.mem (push T i r) (cut H (S i)))) ∧
    ∀ T, M.mem T (cut H n) → E T

theorem High.rect (h : High W n e E) : Rectangle W n e E := by
  obtain ⟨K,b,c,f⟩ := h
  exact ⟨K,b,fun i v T t => (c i v T t).rich,f⟩

theorem High.mono (h : High W n e E) (g : ∀ T, E T → E' T) : High W n e E' := by
  obtain ⟨K,b,c,f⟩ := h
  exact ⟨K,b,c,fun T t => g _ (f T t)⟩

theorem add_cylinder (n e w : N M) :
    ∃ t, look t n = w ∧ ∀ i, i < n → look t i = look e i := by
  let f := fun i => if i = n then w else look e i
  let i := Num.norm (V.root M)
  have d : Inside f :=
    graph_exists (Num.cond (i.eq (Num.const n)) (Num.const w) ((Num.const e).look i))
  exact ⟨tab (S n) f,(look_tab d (next _)).trans (ite_eq_left rfl),
    fun _ v => (look_tab d (ltS.mpr (.inr v))).trans (ite_eq_right (ne_of_lt v))⟩

theorem High.extend (X : M.obj)
    (h : High W n e (fun T => HighDraw W n w (fun r => M.mem (push T n r) X))) :
    ∃ u, High W (S n) u (fun T => M.mem T X) := by
  obtain ⟨u,y,p⟩ := add_cylinder n e w
  obtain ⟨K,b,c,f⟩ := h
  let g := fun i => if i = S n then X else cut K i
  let j := Num.norm (V.root M)
  obtain ⟨H,a⟩ := seq_exists M (f:=g) (V.ite (j.eq (Num.const _)) (V.const _) (cutD (V.const _) j))
  have old (i) (v : i ≤ n) : cut H i = cut K i := by
    rw [cut,a];exact ite_eq_right (ne_of_lt (ltS.mpr v))
  have last : cut H (S n) = X := by rw [cut,a];exact ite_eq_left rfl
  refine ⟨u,H,by rw [old _ (zle _)];exact b,?_,fun _ v => last ▸ v⟩
  intro i l T t
  rw [old _ (ltS.mp l)] at t
  rcases ltS.mp l with rfl|v
  · rw [last,y];exact f T t
  rw [old _ (Sle.mpr v),p _ v]
  exact c i v T t

end CohenWords.Internal
