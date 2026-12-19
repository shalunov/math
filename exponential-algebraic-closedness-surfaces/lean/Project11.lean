module
public import Expr11
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Path.RealSigns

variable {α β : Type} {A : Params β} {U : Set (α → ℂ)} {k : β → α} {n : ℕ}

def point (v : Coord n → ℂ) : Point n :=
  (fun i => v (.inl i),fun i => v (.inr i))

def Stable (U : Set (α → ℂ)) (P : α → Prop) :=
  ∀ {β : Type} (A : Params β) (k : β → α), Inputs U A k → Semi A (fun x => P (k x))

def fill (s : Finset (Coord n)) (v w : Coord n → ℂ) (j : Coord n) :=
  if j ∈ s then w j else v j

theorem partial_projection (proj : ScalarProjection) {P : α × Point n → Prop}
    (h : Stable (extra U n) P) (s : Finset (Coord n)) (hk : Inputs U A k)
    (v : β → Coord n → ℂ) (hv : ∀ j, Pair A (fun x => v x j)) :
    Semi A (fun x => ∃ w, P (k x,point (fill s (v x) w))) := by
  induction s using Finset.induction_on generalizing β with
  | empty =>
    have hh : Inputs (extra U n) A (fun x => (k x,point (v x))) := by
      rintro _ (⟨f,hf,rfl⟩|⟨j,rfl⟩)
      · exact hk f hf
      cases j with
      | inl i => exact hv (.inl i)
      | inr i => exact hv (.inr i)
    apply (h _ _ hh).congr
    intro x
    have emp (w : Coord n → ℂ) : fill ∅ (v x) w = v x := by funext i; simp [fill]
    simp [emp]
  | @insert i s hi ih =>
    let upd (x : β) (z : ℂ) (j : Coord n) := if j = i then z else v x j
    have e (x : β) (w : Coord n → ℂ) (z : ℂ) :
        fill s (upd x z) w = fill (insert i s) (v x) (Function.update w i z) := by
      ext j
      by_cases hj : j = i
      · simp [hj,fill,upd,hi]
      simp [fill,upd,hj]
    have hu (j : Coord n) : Pair (two A) (fun x => upd x.1.1 (fresh x) j) := by
      by_cases hj : j = i
      · simpa [upd,hj] using Pair.fresh A
      simpa [upd,hj] using (hv j).old
    have hnew : Inputs U (two A) (fun x => k x.1.1) := fun _ hf => (hk _ hf).old
    have he := ih hnew (fun x => upd x.1.1 (fresh x)) hu
    apply (two_projection proj
      (fun x z => ∃ w, P (k x,point (fill s (upd x z) w))) he).congr
    intro x
    constructor
    · rintro ⟨z,w,hw⟩
      rw [e] at hw
      exact ⟨_,hw⟩
    rintro ⟨w,hw⟩
    refine ⟨w i,w,?_⟩
    rwa [e,Function.update_eq_self]

theorem project (proj : ScalarProjection) {P : α × Point n → Prop}
    (h : Stable (extra U n) P) : Stable U (fun x => ∃ p, P (x,p)) := by
  intro β A k hk
  apply (partial_projection proj h Finset.univ hk (fun _ _ => 0)
    (fun _ => ⟨A.const _,A.const _⟩)).congr
  intro x
  have full (w : Coord n → ℂ) : fill Finset.univ (fun _ => 0) w = w := by funext i; simp [fill]
  simp only [full]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_,hw⟩
  rintro ⟨p,hp⟩
  exact ⟨coords p,hp⟩

theorem eliminate (proj : ScalarProjection) {P : α → Prop}
    (h : Form false U P) : Stable U P := by
  induction h with
  | eq hf hg => exact fun _ _ hk => eq_atom hf hg hk
  | lt hf hg => exact fun _ _ hk => (expr hf hk).1.lt (expr hg hk).1
  | neg _ ih => exact fun _ _ hk => (ih _ _ hk).neg
  | conj _ _ i j => exact fun _ _ hk => (i _ _ hk).conj (j _ _ hk)
  | ex _ ih => exact project proj ih
end EAC.ResultI.Count.HP.Path.RealSigns
end
