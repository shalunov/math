import IUPrintedBoundingNumber

open Set Function Ordinal Order Filter Cardinal
open scoped Classical Cardinal
namespace InvariantsUniversality.Chapter1
noncomputable section
universe u

def printedRow (m : ℕ) : Set (ℕ×ℕ) := {p | p.1=m}

/-- Sharp strip lemma, with a single numerical cap outside a finite
initial row bank, not merely a finite number of individually bounded rows. -/
theorem printedStrip_uniform_off_finite_rows {ell : Ordinal.{u}}
    (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell) (mono : Monotone r) (cof : ∀ b<ell,∃ n,b<r n)
    (F : Set (ℕ→ℕ)) (un : printedUnboundedFamily F) (fm : ∀ f∈F,Monotone f)
    (v : ℕ×ℕ→Ordinal.{u}) (hv : ∀ p,v p<ell)
    (bounds : ∀ f∈F,cut v (printedStrip f)<ell) :
    ∃ N : ℕ,∃ d<ell,∀ m≥N,∀ k,v (m,k)≤d := by
  by_contra! h
  have step (n N : ℕ) : ∃ m≥N,∃ k,r n<v (m,k) := h N _ (hr n)
  choose rows hrows columns hval using step
  let l : ℕ→ℕ := Nat.rec 0 (fun n M=>rows n M+1)
  let a (n : ℕ) := rows n (l n)
  let b (n : ℕ) := columns n (l n)
  have inc : StrictMono a := strictMono_nat_of_lt_succ fun n=>
    (show a n<l (n+1) from Nat.lt_succ_self _).trans_le (hrows (n+1) (l (n+1)))
  obtain ⟨f,hf,hit⟩ := printedStrip_infinitely_hits un fm a b inc
  obtain ⟨N,hN⟩ := cof _ (bounds f hf)
  obtain ⟨n,hn,hmem⟩ := hit N
  have high := (hN.trans_le (mono hn)).trans (hval n (l n))
  exact high.not_ge (le_cut (fun t=>(hv t).le) hmem)

/-- The same strip hypotheses bound every observed subset meeting each
row only finitely: finite early rows contribute only finitely many of
its entries, and one common cap controls the remaining tail. -/
theorem printedStrip_cut_lt_of_row_finite {ell : Ordinal.{u}}
    (v : ℕ×ℕ→Ordinal.{u}) (hv : ∀ p,v p<ell)
    (off : ∃ N : ℕ,∃ d<ell,∀ m≥N,∀ k,v (m,k)≤d)
    (U : Set (ℕ×ℕ)) (finite : ∀ m,(U∩printedRow m).Finite) :
    cut v U<ell := by
  obtain ⟨N,d,hd,off⟩ := off
  let H := ⋃ (m : Fin N),U∩printedRow m.val
  have hf : H.Finite := Set.finite_iUnion (fun m : Fin N=>finite m.val)
  by_cases hn : H.Nonempty
  · let _ : Finite ↑H := hf.to_subtype
    let _ : Nonempty ↑H := hn.to_subtype
    obtain ⟨p,hp⟩ := Finite.exists_max (fun x : H=>v x.val)
    have e : cut v U≤max d (v p.val) := (cut_le_iff (fun t=>(hv t).le) U).2 fun t ht=>by
      rcases le_or_gt N t.1 with lt|lt
      · exact (off t.1 lt t.2).trans (le_max_left _ _)
      · have hmem : t∈H := mem_iUnion.2 ⟨⟨t.1,lt⟩,ht,rfl⟩
        exact (hp ⟨t,hmem⟩).trans (le_max_right _ _)
    exact e.trans_lt (max_lt hd (hv p.val))
  · have e : cut v U≤d := (cut_le_iff (fun t=>(hv t).le) U).2 fun t ht=>by
      rcases le_or_gt N t.1 with lt|lt
      · exact off t.1 lt t.2
      · exact (hn ⟨t,mem_iUnion.2 ⟨⟨t.1,lt⟩,ht,rfl⟩⟩).elim
    exact e.trans_lt hd

theorem printedStrip_finitely_many_reached_rows {ell : Ordinal.{u}}
    (v : ℕ×ℕ→Ordinal.{u}) (hv : ∀ p,v p<ell)
    (off : ∃ N : ℕ,∃ d<ell,∀ m≥N,∀ k,v (m,k)≤d) :
    {m | cut v (printedRow m)=ell}.Finite := by
  obtain ⟨N,d,hd,off⟩ := off
  apply (Set.finite_lt_nat N).subset
  rintro m (h : cut v (printedRow m)=ell)
  change m<N
  apply lt_of_not_ge
  intro hn
  have le : cut v (printedRow m)≤d := (cut_le_iff (fun t=>(hv t).le) (printedRow m)).2 fun p hp=>by
    change p.1=m at hp
    exact off p.1 (hp.symm ▸ hn) p.2
  rw [h] at le
  exact hd.not_ge le

def printedRowVector (r : ℕ→Ordinal.{u}) (m : ℕ) (p : ℕ×ℕ) : Ordinal.{u} :=
  if p.1=m then r p.2 else 0

theorem printedRowVector_lt {ell : Ordinal.{u}} (he : 0<ell) (r : ℕ→Ordinal.{u})
    (hr : ∀ n,r n<ell) (m : ℕ) (p : ℕ×ℕ) : printedRowVector r m p<ell := by
  unfold printedRowVector
  split
  · exact hr _
  · exact he

theorem printedRowVector_cut_finite {ell : Ordinal.{u}} (he : 0<ell) (r : ℕ→Ordinal.{u})
    (hr : ∀ n,r n<ell) (m : ℕ) (U : Set (ℕ×ℕ)) (finite : (U∩printedRow m).Finite) :
    cut (printedRowVector r m) U<ell := by
  let v := printedRowVector r m
  have h (p) := printedRowVector_lt he r hr m p
  by_cases hn : (U∩printedRow m).Nonempty
  · let _ : Finite ↑(U∩printedRow m) := finite.to_subtype
    let _ : Nonempty ↑(U∩printedRow m) := hn.to_subtype
    obtain ⟨p,hp⟩ := Finite.exists_max (fun x : ↥(U∩printedRow m)=>v x.val)
    have le : cut v U≤v p.val := (cut_le_iff (fun t=>(h t).le) U).2 fun t ht=>by
      by_cases eq : t.1=m
      · exact hp ⟨t,ht,eq⟩
      · simp only [v,printedRowVector,ite_eq_right eq,zero_le]
    exact le.trans_lt (h p.val)
  · have le : cut v U≤0 := (cut_le_iff (fun t=>(h t).le) U).2 fun t ht=>by
      have neq : t.1≠m := fun e=>hn ⟨t,ht,e⟩
      simp only [printedRowVector,ite_eq_right neq,le_rfl]
    exact le.trans_lt he

theorem printedRowVector_cut_infinite {ell : Ordinal.{u}} (he : 0<ell) (r : ℕ→Ordinal.{u})
    (hr : ∀ n,r n<ell) (mono : Monotone r) (cof : ∀ b<ell,∃ n,b<r n)
    (m : ℕ) (U : Set (ℕ×ℕ)) (inf : (U∩printedRow m).Infinite) :
    cut (printedRowVector r m) U=ell := by
  let v := printedRowVector r m
  have h (p) := printedRowVector_lt he r hr m p
  refine (cut_le_height (fun p=>(h p).le) U).antisymm (le_of_not_gt fun bad=>?_ )
  obtain ⟨n,hn⟩ := cof _ bad
  have exist : ∃ k≥n,(m,k)∈U := by
    by_contra! nt
    apply inf
    apply (Set.finite_range (fun k : Fin n=>(m,k.val))).subset
    rintro ⟨j,k⟩ ⟨hu,row⟩
    have eq : j=m := row
    subst j
    exact ⟨⟨k,lt_of_not_ge (fun h=>nt k h hu)⟩,rfl⟩
  obtain ⟨k,hk,hu⟩ := exist
  have le := le_cut (fun t=>(h t).le) hu
  have atK : v (m,k)=r k := by simp [v,printedRowVector]
  change v (m,k)≤cut v U at le
  rw [atK] at le
  exact (hn.trans_le (mono hk)).not_ge le

#print axioms printedStrip_uniform_off_finite_rows
#print axioms printedStrip_cut_lt_of_row_finite
#print axioms printedStrip_finitely_many_reached_rows
#print axioms printedRowVector_cut_finite
#print axioms printedRowVector_cut_infinite
end
end InvariantsUniversality.Chapter1
