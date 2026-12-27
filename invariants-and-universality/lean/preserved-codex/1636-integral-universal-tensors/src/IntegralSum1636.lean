import IntegralEchelon1636

/-! Reassemble the free part and the torsion kernel. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1645
open scoped Classical
variable {A J K M N : Type} [CompleteBooleanAlgebra A] [AddCommGroup M] [AddCommGroup N]
    {p q : A} {G : GroupName A lam} {h : G.abelian ⊤} {s : Permits A V} {n : ℕ}

theorem eval_comp (f : M →+ N) (g : J → M) (u : Word J) :
    eval (f ∘ g) u = f (eval g u) := by
  induction u using Finsupp.induction with
  | zero => simp
  | single_add i k w _ _ ih =>
    rw [map_add,map_add,eval_one,eval_one,ih,map_add,map_zsmul];rfl

theorem eval_sum (g : J → M) (f : K → M) (u : Word J) (v : Word K) :
    eval (Sum.elim g f) (u.sumElim v) = eval g u + eval f v := by
  induction u using Finsupp.induction with
  | zero =>
    rw [map_zero,zero_add]
    induction v using Finsupp.induction with
    | zero =>
      have hz : (0 : Word J).sumElim (0 : Word K) = 0 := by ext i;cases i <;> rfl
      rw [hz,map_zero,map_zero]
    | single_add i k w _ _ ih =>
      have e : (0 : Word J).sumElim (Finsupp.single i k + w) =
          Finsupp.single (.inr i) k + (0 : Word J).sumElim w := by
        ext j
        cases j <;> simp [Finsupp.single_apply]
      rw [e,map_add,eval_one,ih,map_add,eval_one];rfl
  | single_add i k w _ _ ih =>
    have e : (Finsupp.single i k + w).sumElim v =
        Finsupp.single (.inl i) k + w.sumElim v := by
      ext j
      cases j <;> simp [Finsupp.single_apply]
    rw [e,map_add,eval_one,ih,map_add,eval_one,add_assoc];rfl

abbrev Key := Sec.Pivot ⊕ Tag
def ord : Key → ℕ := Sum.elim (fun _ => 0) Prod.snd

def joinPerm (s : Permits A J) (t : Permits A K) : Permits A (J ⊕ K) :=
  {x | Sum.elim (fun i => (i,x.2) ∈ s) (fun j => (j,x.2) ∈ t) x.1}

theorem join_live {s : Permits A J} {t : Permits A K} {u : Word J} {v : Word K} :
    active (joinPerm s t) p (u.sumElim v) ↔ active s p u ∧ active t p v := by
  constructor
  · intro ha
    exact ⟨fun i hi => ha (.inl i) (by simpa using hi),fun j hj => ha (.inr j) (by simpa using hj)⟩
  · rintro ⟨hu,hv⟩ (i|j) hi
    · exact hu i (by simpa using hi)
    · exact hv j (by simpa using hi)

structure Stage (h : G.abelian ⊤) where
  basis : Key → Sec h
  dom : Permits A Key
  kill : ∀ j p, (j,p) ∈ dom → (ord j : ℤ) • Sec.restrict p (basis j) = 0
  indep : ∀ p : A, ⊥ < p → ∀ u, active dom p u → Sec.restrict p (eval basis u) = 0 →
    ∀ j, (ord j : ℤ) ∣ u j

namespace Sec
variable {t : Permits A Tag}
def combined (h : G.abelian ⊤) (n : ℕ) : Key → Sec h :=
  Sum.elim (liftGen h) ((torsion h n).subtype ∘ torsionGen h n)

theorem combined_eq (u : Word Pivot) (v : Word Tag) :
    eval (combined h n) (u.sumElim v) =
      eval (liftGen h) u + (eval (torsionGen h n) v).val := by
  rw [combined,eval_sum,eval_comp];rfl

def stage (hf : Free (action h) (gen h) s)
    (ht : Pure (act h n) (torsionGen h n) Prod.snd t) : Stage h where
  basis := combined h n
  dom := joinPerm (permitted h s n) t
  kill := by
    rintro (j|j) p hj
    · exact zero_smul ℤ _
    · exact congrArg Subtype.val (ht.killed j p hj)
  indep := by
    intro p hp z hz he
    obtain ⟨⟨u,v⟩,rfl⟩ := (Finsupp.sumFinsuppEquivProdFinsupp
      (α := Pivot) (β := Tag) (γ := ℤ)).symm.surjective z
    change active _ _ (u.sumElim v) at hz
    change restrict p (eval _ (u.sumElim v)) = 0 at he
    rw [combined_eq,map_add] at he
    obtain ⟨hu,hv⟩ := join_live.mp hz
    have e := congrArg (fun x : Sec h => n • x) he
    rw [smul_add,← map_nsmul (restrict p),← map_nsmul (restrict p),show n • (eval (torsionGen h n) v).val = 0 from
      (eval (torsionGen h n) v).property,map_zero,add_zero,smul_zero] at e
    have eu := lift_free hf hp hu e
    subst u
    rw [map_zero,map_zero,zero_add] at he
    rintro (j|j)
    · exact dvd_zero _
    · have ee : (act h n).cut p (eval (torsionGen h n) v) =
          (0 : ℤ) • (act h n).cut p 0 := by
        rw [zero_smul]; exact Subtype.ext he
      obtain ⟨b,hb⟩ := ht.division p hp _ hv 0 0 ee j
      rw [zero_mul,sub_zero] at hb
      exact hb

end Sec
end IU.Model1636.Integral
