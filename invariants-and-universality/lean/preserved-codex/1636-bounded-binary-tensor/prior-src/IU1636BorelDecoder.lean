import IU1636NamedInterval
import TGNames1645

/-! Finite arity on the same Cantor space and the same named square.
The codes below use only Boolean parameters, coordinate cylinders,
complement and countable union. All quantifiers over subsets of the
ordinal powers are the public W-name quantifiers. -/
noncomputable section
namespace IU.Model1636.Hosts
open Steps Cardinal IU1632 IU1633 IU1633.Names IU1645 EastonBV EastonBV.Name
open IU.Root.Ch17.JointGroups
variable {A I : Type} [CompleteBooleanAlgebra A] {W : Name A}

inductive Borel : IU1633.Test A I → Prop where
  | const (b : A) : Borel (fun _ => b)
  | coord (i : I) (n : ℕ) : Borel (fun x => x i n)
  | neg {f : IU1633.Test A I} : Borel f → Borel (fun x => (f x)ᶜ)
  | union {J : Type} [Countable J] (f : J → IU1633.Test A I) :
      (∀ j, Borel (f j)) → Borel (fun x => ⨆ j, f j x)

theorem Borel.inter {J : Type} [Countable J] (f : J → IU1633.Test A I)
    (h : ∀ j, Borel (f j)) : Borel (fun x => ⨅ j, f j x) := by
  simpa only [compl_iSup,compl_compl] using
    (Borel.union (fun j x => (f j x)ᶜ) (fun j => (h j).neg)).neg

theorem Borel.inf {f g : IU1633.Test A I} (hf : Borel f) (hg : Borel g) :
    Borel (fun x => f x ⊓ g x) := by
  have h := Borel.inter (fun j : Bool => if j then g else f) (by
    intro j; cases j; exact hf; exact hg)
  simpa only [iInf_bool_eq,ite_true,Bool.false_eq_true,ite_false,inf_comm] using h

theorem borel_substitution {T : IU1633.Test A (Fin 2)} (h : FSigma T)
    (y : (I → RealName A) → Fin 2 → RealName A)
    (hy : ∀ i n, Borel (fun x => y x i n)) : Borel (fun x => T (y x)) := by
  obtain ⟨w,hw⟩ := h
  simp only [hw]
  refine Borel.union (fun m x => (openValue (w m) (y x))ᶜ) fun m => Borel.neg ?_
  refine Borel.union (fun c x => w m c ⊓ hit c (y x)) (fun c => (Borel.const _).inf ?_)
  refine Borel.inter (fun a : c => fun x => lit (y x a.val.1 a.val.2.1) a.val.2.2) fun a => ?_
  unfold lit
  split
  · exact hy _ _
  · exact (hy _ _).neg

structure Operation (A : Type) [CompleteBooleanAlgebra A] (I : Type) where
  run : (I → RealName A) → RealName A
  borel : ∀ n, Borel (fun x => run x n)
  congr : ∀ p x y, (∀ i, Agree p (x i) (y i)) → Agree p (run x) (run y)
  all : ∀ t : (I → V) → RealName A, ∃ g : I → V → RealName A,
    ∀ x, t x = run (fun i => g i (x i))

theorem binary (h : NamedDecoder W) :
    ∃ F : Operation A (Fin 2), F.run = readRows (test W) := by
  refine ⟨⟨readRows (test W),fun n => ?_,?_,h.2.2.2.2⟩,rfl⟩
  · obtain ⟨K,_,hk,he⟩ := h.2.2.2.1 n
    simp only [← he]
    exact borel_substitution ((fsigma_iff (Fin 2) K).mpr hk) id (fun i j => Borel.coord i j)
  · exact fun p x y h n => test_ext W p _ _ (fun k j => h k (Nat.pair n j))

theorem finite_operations (h : NamedDecoder W) (n : ℕ) :
    Nonempty (Operation A (Fin (n+1))) := by
  induction n with
  | zero =>
    refine ⟨⟨fun x => x 0,fun n => Borel.coord _ n,fun _ _ _ he => he 0,fun t => ?_⟩⟩
    refine ⟨fun _ i => t (fun _ => i),fun x => congrArg t (funext fun i => ?_)⟩
    exact congrArg x (Fin.ext (by omega))
  | succ n ih =>
    obtain ⟨G⟩ := ih
    let y (x : Fin (n+2) → RealName A) (k : Fin 2) :=
      if k = 0 then x 0 else G.run (fun j => x j.succ)
    refine ⟨⟨fun x => readRows (test W) (y x),fun m => ?_,?_,?_⟩⟩
    · obtain ⟨K,_,hk,he⟩ := h.2.2.2.1 m
      simp only [← he]
      refine borel_substitution ((fsigma_iff (Fin 2) K).mpr hk) y (fun i j => ?_)
      by_cases hi : i = 0
      · simp only [y,ite_eq_left hi]; exact Borel.coord _ _
      · simp only [y,ite_eq_right hi]
        have reindex {f : IU1633.Test A (Fin (n+1))} (hf : Borel f) :
            Borel (fun x : Fin (n+2) → RealName A => f (fun j => x j.succ)) := by
          induction hf with
          | const => exact Borel.const _
          | coord i k => exact Borel.coord i.succ k
          | neg _ ih => exact ih.neg
          | union f _ ih => exact Borel.union (fun i x => f i (fun j => x j.succ)) ih
        exact reindex (G.borel j)
    · intro p x z hx m
      refine test_ext W p _ _ (fun k j => ?_)
      unfold row y
      split
      · exact hx _ _
      · exact G.congr p _ _ (fun i => hx i.succ) _
    · intro t
      obtain ⟨e⟩ := (Cardinal.le_def _ _).mp
        ((interval_finite_tuple_card regular_lam.1 (mk_ord_toType lam).le (n+1)).trans_eq
          (mk_ord_toType lam).symm)
      let : Nonempty V := Cardinal.mk_ne_zero_iff.mp
        ((mk_ord_toType lam).trans_ne (ne_of_gt (aleph0_pos.trans uncountable_lam)))
      let a (x : Square) := t (Fin.cons (x 0) (Function.invFun e (x 1)))
      obtain ⟨g,hg⟩ := h.2.2.2.2 a
      obtain ⟨l,hl⟩ := G.all (fun v => g 1 (e v))
      let b : Fin (n+2) → V → RealName A := Fin.cons (g 0) l
      refine ⟨b,fun x => ?_⟩
      let v := fun j : Fin (n+1) => x j.succ
      let z : Square := fun k => if k = 0 then x 0 else e v
      have he : a z = t x := by
        unfold a
        change t (Fin.cons (x 0) (Function.invFun e (e v))) = _
        rw [Function.leftInverse_invFun e.injective]
        apply congrArg t
        funext i
        cases i using Fin.cases <;> simp [v]
      refine he.symm.trans ((hg z).trans (congrArg (readRows (test W)) (funext fun k => ?_)))
      fin_cases k
      · rfl
      · change g 1 (e v) = G.run (fun j => b j.succ (x j.succ))
        simpa only [b,Fin.cons_succ] using hl v

end IU.Model1636.Hosts
