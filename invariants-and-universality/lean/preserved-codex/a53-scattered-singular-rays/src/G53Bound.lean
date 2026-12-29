import G53Cut
import G53Records
import Mathlib.Data.Set.Card

/-!
The quantitative active-section estimate. A coefficient records the sum
of Q-values of directed occurrences with one given pullback ray. The
portrait on a subtree can be decoded from just the coefficients whose
rays pass through its root.
-/
noncomputable section
namespace G53
open Set

abbrev Coeff := ZMod 2 × ZMod 2

/-- Cycles the Q-values of b,c,d in that order. -/
def rotate (z : Coeff) : Coeff := (z.2,z.1 + z.2)

theorem rotate_add (x y : Coeff) : rotate (x+y) = rotate x + rotate y :=
  Prod.ext rfl (add_add_add_comm _ _ _ _)

theorem rotate_iter_add (n : ℕ) (x y : Coeff) :
    rotate^[n] (x+y) = rotate^[n] x + rotate^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,rotate_add]

theorem rotate_iter_zero (n : ℕ) : rotate^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    exact Prod.ext rfl (zero_add _)

theorem rotate_directed {s : Γ} (hs : DirectedGen s) (n : ℕ) :
    Q (sec s (List.replicate n true)) = rotate^[n] (Q s) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have f : DirectedGen (sec s [true]) := by
      rcases hs with rfl|rfl|rfl <;> simp [DirectedGen]
    have t : Q (sec s [true]) = rotate (Q s) := by
      rcases hs with rfl|rfl|rfl <;> simp <;> decide
    rw [List.replicate_succ,← List.singleton_append,sec_append,ih f,t,
      Function.iterate_succ_apply]

/-- Sum coefficients from the cylinder of each extension, then rotate by
the depth of that extension in the original tree. -/
def decode (v : Node) (W : Set Sing) [Fintype W] (z : W → Coeff) : Profile :=
  fun w => rotate^[(v ++ w).length]
    (∑ p : W with pref p.val.val (v ++ w).length = v ++ w, z p)

theorem decode_zero (v : Node) (W : Set Sing) [Fintype W] : decode v W 0 = 0 := by
  funext w
  simp [decode,rotate_iter_zero]

theorem decode_add (v : Node) (W : Set Sing) [Fintype W] (z t : W → Coeff) :
    decode v W (z + t) = decode v W z + decode v W t := by
  funext w
  simp only [decode,Pi.add_apply,Finset.sum_add_distrib,rotate_iter_add]

theorem decode_single (v : Node) (W : Set Sing) [Fintype W] [DecidableEq W] (p : W)
    {s : Γ} (hs : DirectedGen s) :
    decode v W (Pi.single p (Q s)) = signal v s p.val := by
  funext w
  simp only [decode,Pi.single_apply,Finset.sum_ite_eq',Finset.mem_filter,
    Finset.mem_univ,true_and,signal,rotate_directed hs]
  split
  · rfl
  · exact rotate_iter_zero _

universe u
variable {X : Type u} [MulAction Γ X]
variable {A : X → Set Sing} {m : ℕ} {x : X} {v : Node}

/-- The printed coefficient identity, simultaneously at all descendants
of the active vertex. A directed step changes at most one coefficient. -/
theorem path_decode (len : v.length = m) (act : active x v)
    [Fintype ↥(A x ∩ {p : Sing | pref p.val v.length = v})]
    {g : Γ} (path : Path (permit A m) x g) :
    ∃ z, portrait (sec g v) = decode v (A x ∩ {p : Sing | pref p.val v.length = v}) z := by
  classical
  induction path with
  | nil =>
    refine ⟨0,?_⟩
    rw [decode_zero]
    funext w
    simp [portrait]
  | @add t s path next ih =>
    obtain ⟨z,hz⟩ := ih
    by_cases ha : s = a
    · subst s
      exact ⟨z,(portrait_swap _ _).trans hz⟩
    have hs : DirectedGen s := Or.resolve_left next.1 ha
    rw [portrait_add v t hs,hz]
    by_cases e : pref (shift t⁻¹ pole).val v.length = v
    · let p : ↥(A x ∩ {p : Sing | pref p.val v.length = v}) :=
        ⟨shift t⁻¹ pole,path_support path next ha len act e,e⟩
      refine ⟨Pi.single p (Q s) + z,?_⟩
      rw [decode_add,decode_single _ _ _ hs]
    · exact ⟨z,by rw [signal_zero e,zero_add]⟩

/-- For *all* products of permitted paths, the image of their sections
at an active vertex is finite with the stated pointwise bound. -/
theorem path_section_bound (fin : (A x).Finite) (len : v.length = m) (act : active x v) :
    ((fun g : Γ => sec g v) '' {g | Path (permit A m) x g}).Finite ∧
    ((fun g : Γ => sec g v) '' {g | Path (permit A m) x g}).ncard ≤
      2 * 4 ^ (A x ∩ {p : Sing | pref p.val v.length = v}).ncard := by
  let W := A x ∩ {p : Sing | pref p.val v.length = v}
  have fw : W.Finite := fin.inter_of_left _
  let _ : Fintype W := fw.fintype
  let S := (fun g : Γ => sec g v) '' {g | Path (permit A m) x g}
  let T := (univ : Set Bool) ×ˢ (decode v W '' univ)
  have ft : T.Finite := (finite_univ).prod (finite_univ.image _)
  let key (g : Γ) := (Parity.turn g,portrait g)
  have maps : MapsTo key S T := by
    rintro _ ⟨g,h,rfl⟩
    obtain ⟨z,hz⟩ := path_decode len act (A:=A) (g:=g) h
    exact ⟨mem_univ _,z,mem_univ _,hz.symm⟩
  have inj : InjOn key S := by
    intro g _ h _ e
    exact Parity.determine (congrArg Prod.fst e) (congrFun (congrArg Prod.snd e))
  refine ⟨ft.of_injOn maps inj,?_⟩
  calc
    S.ncard ≤ T.ncard := ncard_le_ncard_of_injOn key maps inj ft
    _ = 2 * (decode v W '' univ).ncard := by
      dsimp only [T]
      rw [ncard_prod,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_bool]
    _ ≤ 2 * (univ : Set (W → Coeff)).ncard :=
      Nat.mul_le_mul_left _ (ncard_image_le finite_univ)
    _ = 2 * 4 ^ W.ncard := by
      rw [ncard_univ,Nat.card_fun,Nat.card_coe_set_eq,Nat.card_prod,
        Nat.card_zmod]

end G53
