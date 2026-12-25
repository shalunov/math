import IU1853CarrierHDHL

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- The lower-dimensional one-level theorem rules out the sampled
obstruction on precisely the given schedule. -/
theorem finite_split_of_oneHD {ι : Type} [Finite ι] [Nonempty ι] {s : ℕ → ℕ}
    (hs : StrictMono s) (h0 : s 0 = 0) (h : OneHD ι) :
    ∃ l ≥ 2, FiniteSplit ι s l := by
  apply (finite_split_or_failure ι hs).resolve_right
  intro hf
  obtain ⟨f,hpos,hneg⟩ := lower_failure_on_sampled hs hf
  let Q := {z | f z = false}
  have hn : ¬ SomewhereBox s Qᶜ := by
    rintro ⟨d,r,hr,M,ht,hc,hb⟩
    obtain ⟨z,hz,hfalse⟩ := hneg d r hr M ht hc
    exact hb z hz hfalse
  obtain ⟨M,ht,hc,hb⟩ := h s hs h0 Q hn
  obtain ⟨z,hz,htrue⟩ := hpos M ht hc
  have hfalse : f z = false := hb z hz
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

/-- Both submatrices stay in the original carrier. In the complement
case the root level is exactly j and the tested depth j+1 is at most l. -/
theorem FiniteSplit.on_carrier {ι : Type} [Finite ι] [Nonempty ι] {s : ℕ → ℕ} {l : ℕ}
    (hf : FiniteSplit ι s l) {M : ι → Set BinNode} (ht : OnTree s M)
    (hc : Covers s l M) (Q : Set (ι → BinNode)) :
    (∃ N, SubBox N M ∧ OnTree s N ∧ Covers s 1 N ∧ BoxIn N Q) ∨
      ∃ j < l, ∃ r, r ∈ vectorLevel s j ∧ RootBelow s (j+1) r ∧
        ∃ N, SubBox N M ∧ OnTree s N ∧ CoversAbove s (j+1) r N ∧ BoxIn N Qᶜ := by
  classical
  let c (z : ι → BinNode) := if z ∈ Q then false else true
  rcases hf M hc c with ⟨N,hn,hcov,hcol⟩ | ⟨j,hj,r,hr,N,hn,hcov,hcol⟩
  · refine Or.inl ⟨N,hn,ht.sub hn,hcov,?_⟩
    intro z hz
    by_contra h
    have he : c z = true := ite_eq_right h
    exact Bool.false_ne_true ((hcol z hz).symm.trans he)
  · refine Or.inr ⟨j,hj,r,hr,fun i => ⟨j,Nat.lt_succ_self _,hr i⟩,N,hn,ht.sub hn,hcov,?_⟩
    intro z hz h
    have he : c z = false := ite_eq_left h
    exact Bool.false_ne_true (he.symm.trans (hcol z hz))

/-- Extend a colouring of the given product by a default value.
The two returned subboxes read only the original colouring. -/
theorem FiniteSplit.on_product {ι : Type} [Finite ι] [Nonempty ι] {s : ℕ → ℕ} {l : ℕ}
    (hf : FiniteSplit ι s l) {M : ι → Set BinNode} (ht : OnTree s M)
    (hc : Covers s l M) (c : {z // InProduct M z} → Bool) :
    (∃ N, ∃ hn : SubBox N M, OnTree s N ∧ Covers s 1 N ∧
      ∀ z, ∀ hz : InProduct N z, c ⟨z,fun i => hn i (hz i)⟩ = false) ∨
      ∃ j < l, ∃ r, r ∈ vectorLevel s j ∧ RootBelow s (j+1) r ∧
        ∃ N, ∃ hn : SubBox N M, OnTree s N ∧ CoversAbove s (j+1) r N ∧
          ∀ z, ∀ hz : InProduct N z, c ⟨z,fun i => hn i (hz i)⟩ = true := by
  classical
  let f (z : ι → BinNode) := if hz : InProduct M z then c ⟨z,hz⟩ else false
  have read (z : ι → BinNode) (hz : InProduct M z) : f z = c ⟨z,hz⟩ := dite_eq_left hz
  rcases hf.on_carrier ht hc {z | f z = false} with
    ⟨N,hn,ht',hcov,hbox⟩ | ⟨j,hj,r,hr,hr',N,hn,ht',hcov,hbox⟩
  · refine Or.inl ⟨N,hn,ht',hcov,?_⟩
    intro z hz
    exact (read z (fun i => hn i (hz i))).symm.trans (hbox z hz)
  · refine Or.inr ⟨j,hj,r,hr,hr',N,hn,ht',hcov,?_⟩
    intro z hz
    exact (read z (fun i => hn i (hz i))).symm.trans (Bool.eq_true_of_not_eq_false (hbox z hz))

#print axioms finite_split_of_oneHD
#print axioms FiniteSplit.on_carrier
#print axioms FiniteSplit.on_product

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
