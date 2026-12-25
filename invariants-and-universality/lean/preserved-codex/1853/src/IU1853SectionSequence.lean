import IU1853SectionDichotomy

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}

/-- The two sequences in Lemma 3.16. The matrix level and the rank of
the section are compared on b. The factors themselves lie on a. -/
def SectionSequence (a b : ℕ → ℕ) (P : (ι → BinNode) → BinNode → Prop)
    (k : ℕ) (t : BinNode) (n : ℕ → ℕ) (X : ℕ → Set BinNode) : Prop :=
  n 0 = k ∧ StrictMono n ∧ X 0 = {y | InTree b y ∧ t <+: y} ∧ Antitone X ∧
    (∀ p, Somewhere b (X p)) ∧
    ∀ p, ∀ y ∈ X (p+1), ∀ l ≥ n (p+1), Tall b y l →
      ∀ M, OnLevel a l M → Covers a (n (p+1)) M → Hits a P (n p) y M

theorem section_sequence [Finite ι] (ha : StrictMono a) (hb : StrictMono b)
    (hp : Normalized a b P) (hno : NoAvoidProduct a b P) (k : ℕ)
    {t : BinNode} (ht : InTree b t) : ∃ n X, SectionSequence a b P k t n X := by
  classical
  let S := ℕ × {Y : Set BinNode // Somewhere b Y}
  have step (s : S) : ∃ s' : S, s.1 < s'.1 ∧ s'.2.val ⊆ s.2.val ∧
      ∀ y ∈ s'.2.val, ¬ Bad a P (Tall b) s.1 s'.1 y := by
    obtain ⟨m,Y,hy,hs,hgood⟩ := section_above ha hb hp hno s.1 s.2.property
    exact ⟨(max (s.1+1) m,⟨Y,hs⟩),(Nat.lt_succ_self s.1).trans_le (le_max_left _ _),hy,
      fun y h hbad => hgood y h (hbad.mono ha (le_max_right _ _))⟩
  choose next hlt hsub hgood using step
  let Y₀ := {y | InTree b y ∧ t <+: y}
  have hY : Somewhere b Y₀ :=
    ⟨fun _ h => h.1,t,ht,fun u hu htu => ⟨u,⟨hu,htu⟩,List.prefix_rfl⟩⟩
  let s : ℕ → S := Nat.rec (motive := fun _ => S) (k,⟨Y₀,hY⟩) (fun _ z => next z)
  refine ⟨fun p => (s p).1,fun p => (s p).2.val,rfl,
    strictMono_nat_of_lt_succ (fun p => hlt (s p)),rfl,
    antitone_nat_of_succ_le (fun p => hsub (s p)),fun p => (s p).2.property,?_⟩
  intro p y hy l hl hTall M hL hm
  by_contra hmiss
  exact hgood (s p) y hy ⟨l,hl,hTall,M,hL,hm,hmiss⟩

#print axioms section_sequence

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
