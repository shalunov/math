import IU15125FMBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

namespace InvariantsUniversality.ResidualDetector.Whole

universe u v w
noncomputable section

/-- A directed version of the elementary finite color bound. -/
def blockBound : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * blockBound n + 1

namespace AbelianBlock

/-- Given a pivot x, the points y of one outgoing color cannot use that
color among themselves. Iterating the partition bounds the entire set,
even when no finiteness of the points is known in advance. -/
private theorem colorCover {A : Type u} {I : Type w} (R : I → A → A → Prop)
    (ht : ∀ i x y z, R i x y → R i x z → R i y z → False)
    (n : ℕ) (s : Finset I) (hn : s.card = n) (X : A → Prop)
    (he : ∀ x y, X x → X y → x ≠ y → ∃ i ∈ s, R i x y) :
    ∃ t : Finset A, t.card ≤ blockBound n ∧ ∀ x, X x → x ∈ t := by
  classical
  induction n generalizing s X with
  | zero =>
    by_cases h : ∃ x, X x
    · obtain ⟨x,hx⟩ := h
      refine ⟨{x},by simp [blockBound],fun y hy => Finset.mem_singleton.mpr ?_⟩
      by_contra hne
      obtain ⟨i,hi,_⟩ := he y x hy hx hne
      exact (Finset.notMem_empty i) (Finset.card_eq_zero.mp hn ▸ hi)
    · exact ⟨∅, Nat.zero_le _, fun x hx => (h ⟨x,hx⟩).elim⟩
  | succ n ih =>
    by_cases h : ∃ x, X x
    · obtain ⟨x,hx⟩ := h
      have step (i : I) : ∃ t : Finset A, t.card ≤ blockBound n ∧
          ∀ y, X y → i ∈ s → R i x y → y ∈ t := by
        by_cases hi : i ∈ s
        · have hs : (s.erase i).card = n := by rw [Finset.card_erase_of_mem hi, hn, Nat.succ_sub_one]
          have hstep (y z : A) (hy : X y ∧ R i x y) (hz : X z ∧ R i x z) (hne : y ≠ z) :
              ∃ j ∈ s.erase i, R j y z := by
            obtain ⟨j,hj,hR⟩ := he y z hy.1 hz.1 hne
            exact ⟨j,Finset.mem_erase.mpr ⟨fun e => ht i x y z hy.2 hz.2 (e ▸ hR),hj⟩,hR⟩
          obtain ⟨t,hs',ht'⟩ := ih _ hs (fun y => X y ∧ R i x y) hstep
          exact ⟨t,hs',fun y hy _ hr => ht' y ⟨hy,hr⟩⟩
        · exact ⟨∅,Nat.zero_le _,fun _ _ h _ => (hi h).elim⟩
      choose t hcard hmem using step
      refine ⟨insert x (s.biUnion t),?_,fun y hy => ?_⟩
      · have hcard' := s.card_biUnion_le_card_mul t (blockBound n) (fun i _ => hcard i)
        rw [hn] at hcard'
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard' 1)
      · by_cases hxy : x = y
        · exact Finset.mem_insert.mpr (Or.inl hxy.symm)
        · obtain ⟨i,hi,hr⟩ := he x y hx hy hxy
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i,hi,hmem i y hy hi hr⟩))
    · exact ⟨∅, Nat.zero_le _, fun x hx => (h ⟨x,hx⟩).elim⟩

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

open ActualDifferenceTerm ActualFourTermFunction


/-- The two evaluations of a Day term used in the difference term induction. -/
private def Stage (γ : Congruence σ A) (m : Term σ (Fin 4)) (odd : Bool) : Prop :=
  ∃ q : Term σ (Fin 3), (∀ x z : A, eval3 q x x z = z) ∧ ∀ x y : A, γ.Rel x y →
    eval3 q x y y = eval4 m y y (if odd then y else x) x

private theorem step (γ : Congruence σ A) (hC : C γ γ) (odd : Bool)
    {m n : Term σ (Fin 4)} (hn : ∀ x y : A, eval4 n x y y x = x)
    (he : ∀ x y : A, eval4 m y y (if odd then y else x) x =
      eval4 n y y (if odd then y else x) x)
    (h : Stage γ m odd) : Stage γ n (!odd) := by
  obtain ⟨q,hq,hq'⟩ := h
  let v : Fin 3 := if odd then 1 else 0
  let w : Fin 3 := if odd then 0 else 1
  let r := n.simultaneousSubst ![q,.var v,.var w,q]
  have read (x y z : A) :
      eval3 r x y z = eval4 n (eval3 q x y z) (if odd then y else x)
        (if odd then x else y) (eval3 q x y z) := by
    apply (Term.eval_simultaneousSubst n _ _).trans
    apply congrArg (fun a : Fin 4 → A => n.eval a)
    funext i
    cases odd <;> fin_cases i <;> rfl
  refine ⟨r,fun x z => ?_,fun x y hxy => ?_⟩
  · rw [read,hq]
    cases odd <;> exact hn z x
  · rw [read,hq' x y hxy,he]
    let s := if odd then y else x
    let t := if odd then x else y
    have ht : (if !odd then y else x) = t := by cases odd <;> rfl
    rw [ht]
    let b := eval4 n y y s x
    have hsy : γ.Rel s y := by cases odd <;> first | exact hxy | exact γ.refl _
    have hst : γ.Rel s t := by cases odd <;> first | exact hxy | exact γ.symm hxy
    have hby : γ.Rel b y := by
      have h := term_rel γ n ![y,y,s,x] ![y,y,y,y] (by
        intro i
        fin_cases i
        · exact γ.refl _
        · exact γ.refl _
        · exact hsy
        · exact hxy)
      exact (hn y y) ▸ (show γ.Rel b (eval4 n y y y y) from h)
    have hm := Mat.term (α := γ) (β := γ) n ![b,s,s,b] ![y,y,s,x] ![b,s,t,b] ![y,y,t,x] (by
      intro i
      fin_cases i
      · exact Mat.col hby
      · exact Mat.col hsy
      · exact Mat.row hst
      · exact Mat.col (γ.trans hby (γ.symm hxy)))
    exact hC hm (hn b s)

local notation "F" => ActualFourTermFunction σ A

private def rep (f : F) : Term σ (Fin 4) := Classical.choose f.property

private theorem rep_eval (f : F) (a : Fin 4 → A) : (rep f).eval a = f.val a :=
  (Classical.choose_spec f.property a).symm

/-- FM Theorem 5.5 on one Abelian congruence. We follow the actual modular
path of the four term functions and carry both possible parities. -/
private theorem difference {E : Set (Equation σ)}
    (hA : ModelsEquations E A) (hT : EquationsCongruenceModular E A)
    (γ : Congruence σ A) (hC : C γ γ) :
    ∃ d : Term σ (Fin 3), (∀ x z : A, eval3 d x x z = z) ∧
      ∀ x y : A, γ.Rel x y → eval3 d x y y = x := by
  have states {f : F}
      (h : Congruence.JoinPath (dayAlpha (σ := σ) (A := A) ⊓ dayBeta) dayGamma (var 0) f) :
      (dayAlpha (σ := σ) (A := A)).Rel (var 0) f ∧
        Stage γ (rep f) false ∧ Stage γ (rep f) true := by
    induction h with
    | refl =>
      refine ⟨dayAlpha.refl _,⟨Term.var 2,fun _ _ => rfl,fun x y _ => ?_⟩,
        ⟨Term.var 2,fun _ _ => rfl,fun x y _ => ?_⟩⟩
      · exact (rep_eval (var 0 : F) ![y,y,x,x]).symm
      · exact (rep_eval (var 0 : F) ![y,y,y,x]).symm
    | @tail f g _ hf ih =>
      rcases ih with ⟨ha,hEven,hOdd⟩
      have hag : (dayAlpha (σ := σ) (A := A)).Rel (var 0) g :=
        dayAlpha.trans ha (hf.elim (fun h => h.1) (fun h => dayGamma_le_dayAlpha h))
      have hd (x y : A) : eval4 (rep g) x y y x = x :=
        (rep_eval g ![x,y,y,x]).trans (hag ![x,y,y,x] ⟨rfl,rfl⟩).symm
      refine ⟨hag,?_⟩
      rcases hf with hb | hg
      · have hstep (x y : A) : eval4 (rep f) y y x x = eval4 (rep g) y y x x :=
          (rep_eval f ![y,y,x,x]).trans ((hb.2 ![y,y,x,x] ⟨rfl,rfl⟩).trans (rep_eval g _).symm)
        have hodd := step γ hC false hd hstep hEven
        exact ⟨step γ hC true hd (fun _ _ => rfl) hodd,hodd⟩
      · have hstep (x y : A) : eval4 (rep f) y y y x = eval4 (rep g) y y y x :=
          (rep_eval f ![y,y,y,x]).trans ((hg ![y,y,y,x] rfl).trans (rep_eval g _).symm)
        have heven := step γ hC true hd hstep hOdd
        exact ⟨heven,step γ hC false hd (fun _ _ => rfl) heven⟩
  obtain ⟨d,hl,hr⟩ := (states (actual_day_path hA hT)).2.1
  exact ⟨d,hl,fun x y hxy => (hr x y hxy).trans (rep_eval (var 3 : F) ![y,y,x,x])⟩


/-- Polynomials are ordinary terms. The single variable is none, and
each variable some(a) names a parameter only for this evaluation. -/
private def atPoint (x : A) : Option A → A
  | none => x
  | some a => a

private def combine (d : Term σ (Fin 3)) (p q r : Term σ (Option A)) : Term σ (Option A) :=
  d.simultaneousSubst ![p,q,r]

private theorem combine_eval (d : Term σ (Fin 3)) (p q r : Term σ (Option A)) (x : A) :
    (combine d p q r).eval (atPoint x) =
      eval3 d (p.eval (atPoint x)) (q.eval (atPoint x)) (r.eval (atPoint x)) := by
  exact (Term.eval_simultaneousSubst d _ _).trans
    (congrArg (fun a : Fin 3 → A => d.eval a) (funext (fun i => by fin_cases i <;> rfl)))

/-- On a pair in an Abelian block the relation of polynomial images
is already transitive and symmetric, by the restricted Mal'cev laws.
This realizes the cyclic action needed in FM 10.15 directly by terms. -/
private def polynomialPairs (x y : A) (γ : Congruence σ A)
    (d : Term σ (Fin 3)) (hl : ∀ u v : A, eval3 d u u v = v)
    (hr : ∀ u v : A, γ.Rel u v → eval3 d u v v = u) : Congruence σ A where
  Rel a b := γ.Rel a b ∧ ∃ p : Term σ (Option A), p.eval (atPoint x) = a ∧ p.eval (atPoint y) = b
  refl a := ⟨γ.refl a,.intro (.var (.some a)) ⟨rfl,rfl⟩⟩
  symm {a b} h := by
    obtain ⟨hab,p,hx,hy⟩ := h
    refine ⟨γ.symm hab,combine d (.var (.some b)) p (.var (.some a)),?_,?_⟩
    · rw [combine_eval,hx]
      exact hr b a (γ.symm hab)
    · rw [combine_eval,hy]
      exact hl b a
  trans {a b c} h k := by
    obtain ⟨hab,p,hx,hy⟩ := h
    obtain ⟨hbc,q,kx,ky⟩ := k
    refine ⟨γ.trans hab hbc,combine d p (.var (.some b)) q,?_,?_⟩
    · rw [combine_eval,hx,kx]
      exact hr a b hab
    · rw [combine_eval,hy,ky]
      exact hl b c
  compatible o a b h := by
    choose p ha hb using fun i => (h i).2
    refine ⟨γ.compatible _ _ _ (fun i => (h i).1),.app o p,?_,?_⟩
    · exact congrArg (AlgebraOf.eval (σ := σ) (A := A) o) (funext ha)
    · exact congrArg (AlgebraOf.eval (σ := σ) (A := A) o) (funext hb)

private theorem mat3 (γ : Congruence σ A) (d : Term σ (Fin 3))
    {a b c e f g h i j k l m : A}
    (h₁ : Mat γ γ a b c e) (h₂ : Mat γ γ f g h i) (h₃ : Mat γ γ j k l m) :
    Mat γ γ (eval3 d a f j) (eval3 d b g k) (eval3 d c h l) (eval3 d e i m) := by
  apply Mat.term d ![a,f,j] ![b,g,k] ![c,h,l] ![e,i,m]
  intro r
  fin_cases r
  · exact h₁
  · exact h₂
  · exact h₃

private def color (γ : Congruence σ A) (d : Term σ (Fin 3)) (a b : A) (f : A → A)
    (x y : A) : Prop :=
  γ.Rel (f x) b ∧ γ.Rel (f y) b ∧ eval3 d (f x) (f y) b = a

/-- For a fixed term, equality of two values of its difference at
a common second argument forces equality of the first arguments. -/
private theorem noTriangle (γ : Congruence σ A) (hC : C γ γ)
    (d : Term σ (Fin 3)) (hl : ∀ u v : A, eval3 d u u v = v)
    (hr : ∀ u v : A, γ.Rel u v → eval3 d u v v = u)
    {a b : A} (hab : a ≠ b) (f : A → A) (x y z : A)
    (hxy : color γ d a b f x y) (hxz : color γ d a b f x z) (hyz : color γ d a b f y z) :
    False := by
  have h₁ : γ.Rel (f x) (f y) := γ.trans hxy.1 (γ.symm hxy.2.1)
  have h₂ : γ.Rel (f z) (f y) := γ.trans hyz.2.1 (γ.symm hxy.2.1)
  have k := hC (mat3 γ d (Mat.col h₁) (Mat.row h₂) (Mat.row (γ.symm hxy.2.1)))
    (hxz.2.2.trans hyz.2.2.symm)
  rw [hr _ _ h₁,hl] at k
  have h := hxy.2.2
  rw [k,hl] at h
  exact hab h.symm

/-- Replace all parameters of a polynomial by the fixed class
representatives. The term condition preserves the equation for the
difference, so only m+1 actual term arguments are needed. -/
private theorem reduceParameters {m : ℕ}
    (γ : Congruence σ A) (hC : C γ γ)
    (d : Term σ (Fin 3)) (hl : ∀ u v : A, eval3 d u u v = v)
    (hr : ∀ u v : A, γ.Rel u v → eval3 d u v v = u)
    (z : Fin m → A) (hz : ∀ a, ∃ i, γ.Rel a (z i))
    {a b x y : A} (hab : γ.Rel a b) (hxy : γ.Rel x y)
    (p : Term σ (Option A)) (hx : p.eval (atPoint x) = a) (hy : p.eval (atPoint y) = b) :
    ∃ q : Term σ (Fin (m+1)), color γ d a b (fun t => q.eval (Fin.cons t z)) x y := by
  choose idx hidx using hz
  let r : Option A → Term σ (Fin (m+1))
    | none => .var 0
    | some u => .var (idx u).succ
  let u (t : A) := fun i => (r i).eval (Fin.cons t z)
  have hu (t : A) (i : Option A) : γ.Rel (atPoint t i) (u t i) := by
    cases i with
    | none => exact γ.refl t
    | some w => exact hidx w
  have matrix (s t : A) (hst : γ.Rel s t) :
      Mat γ γ (p.eval (atPoint s)) (p.eval (atPoint t)) (p.eval (u s)) (p.eval (u t)) := by
    apply Mat.term
    intro i
    cases i with
    | none => exact Mat.col hst
    | some w => exact Mat.row (hidx w)
  have h₁ := matrix x y hxy
  have h₂ := matrix y y (γ.refl y)
  rw [hx,hy] at h₁
  rw [hy] at h₂
  have h₃ := hC (mat3 γ d h₁ h₂ (Mat.col (γ.symm hab))) ((hr a b hab).trans (hl b a).symm)
  rw [hl] at h₃
  have kx := term_rel γ p _ _ (hu x)
  have ky := term_rel γ p _ _ (hu y)
  rw [hx] at kx
  rw [hy] at ky
  refine ⟨p.simultaneousSubst r,?_⟩
  unfold color
  simp only [Term.eval_simultaneousSubst]
  exact ⟨γ.trans (γ.symm kx) hab,γ.symm ky,h₃⟩

end AbelianBlock

open AbelianBlock

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

/-- The finite block step in the argument of Freese and McKenzie,
Theorem 10.15. We count the resulting term operations directly. A
single bound applies to infinite candidates as well as to finite ones. -/
theorem abelian_block_bound {E : Set (Equation σ)} {m k : ℕ}
    (hA : ModelsEquations E A) (hT : EquationsCongruenceModular E A)
    (hSI : SI σ A) (γ : Congruence σ A) (hCγ : C γ γ)
    (z : Fin m → A) (hz : ∀ a, ∃ i, γ.Rel a (z i))
    (ops : Fin k → (Fin (m+1) → A) → A)
    (hops : ∀ t : Term σ (Fin (m+1)), ∃ i, ∀ v : Fin (m+1) → A, t.eval v = ops i v) :
    Finite A ∧ Nat.card A ≤ m * blockBound k := by
  classical
  obtain ⟨d,hl,hr⟩ := difference hA hT γ hCγ
  obtain ⟨a,b,hab,hmono⟩ := hSI
  let Q (i : Fin k) (x : A) := ops i (Fin.cons x z)
  let R (i : Fin k) := color γ d a b (Q i)
  have ht : ∀ i x y w, R i x y → R i x w → R i y w → False :=
    fun i => noTriangle γ hCγ d hl hr hab (Q i)
  have cover (j : Fin m) :
      ∃ t : Finset A, t.card ≤ blockBound k ∧ ∀ x, γ.Rel x (z j) → x ∈ t := by
    apply colorCover R ht k Finset.univ (Fintype.card_fin k) (fun x => γ.Rel x (z j))
    intro x y hx hy hne
    have hxy := γ.trans hx (γ.symm hy)
    have hp := hmono (polynomialPairs x y γ d hl hr)
      ⟨x,y,hne,hxy,.var none,rfl,rfl⟩
    obtain ⟨hγ,p,hpx,hpy⟩ := hp
    obtain ⟨q,hq⟩ := reduceParameters γ hCγ d hl hr z hz hγ hxy p hpx hpy
    obtain ⟨i,hi⟩ := hops q
    have hq' : (fun t => q.eval (Fin.cons t z)) = Q i :=
      funext (fun t => hi (Fin.cons t z))
    rw [hq'] at hq
    exact ⟨i,Finset.mem_univ _,hq⟩
  choose t hcard hmem using cover
  have hall (x : A) : x ∈ Finset.univ.biUnion t := by
    obtain ⟨j,hj⟩ := hz x
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hmem j x hj⟩
  let _ : Fintype A := ⟨Finset.univ.biUnion t,hall⟩
  have h := Finset.card_biUnion_le_card_mul Finset.univ t (blockBound k) (fun j _ => hcard j)
  rw [Finset.card_univ,Fintype.card_fin] at h
  exact ⟨inferInstance,by
    rw [Nat.card_eq_fintype_card,← Finset.card_univ]
    exact (Finset.card_le_card (fun x _ => hall x)).trans h⟩

end
end InvariantsUniversality.ResidualDetector.Whole
