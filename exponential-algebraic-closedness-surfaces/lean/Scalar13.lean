module
public import Frontier12
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

abbrev T (b : Bool) (U : Set (α → ℂ)) (f : α → ℝ) := Expr b U (fun a => (f a : ℂ))
abbrev V (b : Bool) (U : Set (α → ℂ)) (x : α → I → ℝ) := ∀ i, T b U (fun a => x a i)

def Test (b : Bool) (P : (I → ℝ) → ℝ → Prop) :=
  ∀ {α : Type} {U : Set (α → ℂ)} {x : α → I → ℝ} {t : α → ℝ},
    V b U x → T b U t → Form b U (fun a => P (x a) (t a))

def Scalar (b : Bool) :=
  ∀ {I : Type} [Fintype I] {P : (I → ℝ) → ℝ → Prop}, Test b P →
    ∃ K, ∀ x, interior {t | P x t} = ∅ → Size (P x) K

theorem of_unary (u : Local.Unary) : Scalar true := by
  intro I _ P h
  let e := Fintype.equivFin I
  have he : Local.Binary (fun x t => P (x ∘ e) t) := fun hx ht =>
    h (x := fun a => _ ∘ e) (fun i => hx (e i)) ht
  obtain ⟨K,hK⟩ := u (P := fun x t => P (x ∘ e) t) he
  refine ⟨K,fun x => ?_⟩
  simpa [Function.comp_def] using hK (x ∘ e.symm)

open Path.RealSigns Polynomial

theorem boundary {A : Params α} {P : α × ℝ → Prop} (hp : Semi (up A) P) :
    ∃ K : ℕ, ∀ x, ∃ s : Finset ℝ, s.card ≤ K ∧
      ∀ t ∉ s, ∀ᶠ z in 𝓝 t, P (x,z) ↔ P (x,t) := by
  classical
  induction hp with
  | @pos f hf =>
    obtain ⟨p,hp,he⟩ := present (A := A) (u := f) hf
    obtain ⟨K,hK⟩ := hp.bd
    refine ⟨K, fun x => ⟨(p x).roots.toFinset,
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hK x)),?_⟩⟩
    intro t ht
    simp only [he]
    by_cases hz : p x = 0
    · simp [hz]
    have hn : (p x).eval t ≠ 0 := fun h => ht (Multiset.mem_toFinset.mpr ((mem_roots hz).mpr h))
    rcases hn.lt_or_gt with h|h
    · filter_upwards [(p x).continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact iff_of_false (not_lt.mpr (le_of_lt (show (p x).eval y < 0 from hy))) h.not_gt
    filter_upwards [(p x).continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact iff_of_true hy h
  | neg _ ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨K,fun x => ?_⟩
    obtain ⟨s,hs,h⟩ := hK x
    exact ⟨s,hs,fun t ht => (h t ht).mono fun _ he => not_congr he⟩
  | conj _ _ i j =>
    obtain ⟨K,hK⟩ := i
    obtain ⟨L,hL⟩ := j
    refine ⟨K+L,fun x => ?_⟩
    obtain ⟨s,hs,h⟩ := hK x
    obtain ⟨v,hv,g⟩ := hL x
    refine ⟨s ∪ v,(Finset.card_union_le ..).trans (Nat.add_le_add hs hv),fun t ht => ?_⟩
    simp only [Finset.mem_union,not_or] at ht
    filter_upwards [h t ht.1,g t ht.2] with y hy gy
    exact and_congr hy gy

theorem scalar_false : Scalar false := by
  intro I _ P h
  let A : Params (I → ℝ) := ⟨fun _ => True,fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  let W := joint (parameters I) ({fun t : ℝ => (t:ℂ)})
  have hp : Form false W (fun z => P z.1 z.2) :=
    h (x := Prod.fst) (fun i => .var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)) (.var (.inr ⟨_,rfl,rfl⟩))
  have hs : Semi (up A) (fun z => P z.1 z.2) := by
    apply eliminate (projection tarski_query) hp (up A) id
    rintro _ (⟨_,⟨i,rfl⟩,rfl⟩|⟨_,rfl,rfl⟩)
    · simp only [Pair,id_eq,Complex.ofReal_re,Complex.ofReal_im]
      exact ⟨Poly.coeff (A := A) (f := fun x : I → ℝ => x i) trivial,(up A).const 0⟩
    simp only [Pair,id_eq,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨Poly.var,(up A).const 0⟩
  obtain ⟨K,hK⟩ := boundary hs
  refine ⟨K,fun x hx s hsub => ?_⟩
  obtain ⟨v,hv,he⟩ := hK x
  refine (Finset.card_le_card (show s ⊆ v from ?_)).trans hv
  intro t ht
  by_contra hn
  have hi : t ∈ interior {z | P x z} :=
    mem_interior_iff_mem_nhds.mpr ((he t hn).mono fun _ h => h.mpr (hsub _ ht))
  rw [hx] at hi
  exact hi

end EAC.ResultI.Count.HP.Uniform
end
