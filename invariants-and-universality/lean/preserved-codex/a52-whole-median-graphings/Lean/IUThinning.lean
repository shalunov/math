import IUGuide
/-!
Controlled two-colourings for width-bounded convex subsets,
including the estimates needed for one thinning step.
-/
noncomputable section
open scoped Classical
open Finset MedianCore.Chains
namespace IUMedian.Thin
variable {I : Type*} [PartialOrder I] {P A : Finset I} {d n : ℕ} {h k : I}

theorem two {f : I → I} (hl : ∀ h ∈ P, f h ≠ h → f h < h) :
    ∃ c : I → Bool, ∀ h ∈ P, f h ≠ h → c (f h) ≠ c h := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases non : P.Nonempty
    · obtain ⟨m,hm,top⟩ := exists_maximal non
      obtain ⟨g,hg⟩ := ih _ (erase_ssubset hm) (fun t ht => hl t (mem_of_mem_erase ht))
      refine ⟨fun x => if x = m then !g (f m) else g x, ?_⟩
      intro h hh ne
      by_cases e : h = m
      · subst h
        simp [ne]
      · have nf : f h ≠ m := fun q => (hl h hh ne).not_ge
          (by rw [q]; exact top hh (q ▸ (hl h hh ne).le))
        simpa [e,nf] using hg h (mem_erase.mpr ⟨e,hh⟩) ne
    · exact ⟨fun _ => false,fun _ hh => (non ⟨_,hh⟩).elim⟩

def L (d : ℕ) := d * 3^d

def Control (P Q : Finset I) (d : ℕ) :=
  ∀ A ⊆ P, Within P A → Width A d → (A ⊆ Q ∨ ∀ h ∈ A, h ∉ Q) → A.card ≤ L d

theorem controlled (hs : Narrow P d) : ∃ Q ⊆ P, Control P Q d := by
  obtain ⟨f,hf⟩ := guide hs
  obtain ⟨c,hc⟩ := two (P:=P) (f:=f) (fun h hh he =>
    ((hf.back h hh).resolve_left (fun p => he p.1)).2.1)
  let Q := P.filter (fun h => c h = true)
  refine ⟨Q,filter_subset _ _,?_⟩
  intro A sub cv wd same
  have fr : Free f A := by
    intro h hh ne t
    apply hc h (sub hh) ne
    rcases same with s|s
    · exact (mem_filter.mp (s t)).2.trans (mem_filter.mp (s hh)).2.symm
    · have l : c (f h) ≠ true := fun e => s _ t (mem_filter.mpr ⟨sub t,e⟩)
      have r : c h ≠ true := fun e => s _ hh (mem_filter.mpr ⟨sub hh,e⟩)
      simp_all only [Bool.not_eq_true]
  obtain ⟨g,hg,t⟩ := dilworth wd
  have h := fibers (A:=A) g (range d) (fun i hi => mem_range.mpr (hg i hi)) (m:=3^d)
    (fun j _ => hf.short A sub cv fr _ (filter_subset _ _) (by
      intro a ha b hb
      obtain ⟨e,q⟩ := mem_filter.mp ha
      obtain ⟨e',q'⟩ := mem_filter.mp hb
      exact t _ e _ e' (q.trans q'.symm)))
  rwa [card_range] at h

/-- The nearest available payers above a retained coordinate. -/
def pays (P Q : Finset I) (h k : I) :=
  h < k ∧ ∀ a ∈ P, h < a → a < k → a ∈ Q

def donors (P Q : Finset I) (h : I) :=
  P.filter (fun k => k ∉ Q ∧ pays P Q h k)

def topPart (Q A : Finset I) :=
  A.filter (fun h => h ∈ Q ∧ ∀ k ∈ A, h < k → k ∈ Q)

def sector (P Q A : Finset I) (k : I) :=
  A.filter (fun h => h ∈ Q ∧ pays P Q h k)

variable {Q : Finset I}

theorem top_bound (hc : Control P Q d) (sub : A ⊆ P)
    (cv : Within P A) (wd : Width A d) : (topPart Q A).card ≤ L d := by
  have s : topPart Q A ⊆ A := filter_subset _ _
  refine hc _ (s.trans sub) ?_ (wd.mono s)
    (.inl (fun _ hh => (mem_filter.mp hh).2.1))
  intro a ha b hb j hj l u
  obtain ⟨x,y,z⟩ := mem_filter.mp ha
  have aj := cv a x b (s hb) _ hj l u
  refine mem_filter.mpr ⟨aj,?_,fun k hk t => z k hk (lt_of_le_of_lt l t)⟩
  rcases l.eq_or_lt with e|e
  · exact e ▸ y
  · exact z _ aj e

theorem sector_bound (hc : Control P Q d) (sub : A ⊆ P)
    (cv : Within P A) (wd : Width A d) (k : I) : (sector P Q A k).card ≤ L d := by
  have s : sector P Q A k ⊆ A := filter_subset _ _
  refine hc _ (s.trans sub) ?_ (wd.mono s)
    (.inl (fun _ hh => (mem_filter.mp hh).2.1))
  intro a ha b hb j hj l u
  obtain ⟨x,y,_,z⟩ := mem_filter.mp ha
  have jk := lt_of_le_of_lt u (mem_filter.mp hb).2.2.1
  have aj := cv a x b (s hb) _ hj l u
  refine mem_filter.mpr ⟨aj,?_,jk,fun w hw t => z w hw (lt_of_le_of_lt l t)⟩
  rcases l.eq_or_lt with e|e
  · exact e ▸ y
  · exact z _ hj e jk

theorem pay_count (hc : Control P Q d) (hs : Narrow P d)
    (sq : Q ⊆ P) (hk : k ∈ P) : (Q.filter (fun h => k ∈ donors P Q h)).card ≤ L d := by
  apply (card_le_card _).trans (sector_bound hc (filter_subset _ _)
    (fun _ _ _ hb _ hj _ u => mem_filter.mpr ⟨hj,lt_of_le_of_lt u (mem_filter.mp hb).2⟩)
    (hs k hk) k)
  intro i hi
  obtain ⟨x,y⟩ := mem_filter.mp hi
  have z := (mem_filter.mp y).2.2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨sq x,z.1⟩,x,z⟩

theorem pay_exists (sub : A ⊆ P) (cv : Within P A) (ha : h ∈ A)
    (hq : h ∈ Q) (ns : h ∉ topPart Q A) :
    ∃ k ∈ A, k ∈ donors P Q h := by
  have ne : (A.filter (fun k => h < k ∧ k ∉ Q)).Nonempty := by
    by_contra t
    exact ns (mem_filter.mpr ⟨ha,hq,fun k hk l => by_contradiction fun nk =>
      t ⟨k,mem_filter.mpr ⟨hk,l,nk⟩⟩⟩)
  obtain ⟨k,hk,mi⟩ := exists_minimal ne
  obtain ⟨x,y,z⟩ := mem_filter.mp hk
  refine ⟨k,x,mem_filter.mpr ⟨sub x,z,y,?_⟩⟩
  intro i hi l u
  by_contra q
  exact u.not_ge (mi (mem_filter.mpr ⟨cv _ ha _ x _ hi l.le u.le,l,q⟩) u.le)


theorem control_swap (hc : Control P Q d) : Control P (P \ Q) d := by
  intro A s cv wd b
  apply hc A s cv wd
  rcases b with b|b
  · exact .inr (fun _ x => (mem_sdiff.mp (b x)).2)
  · exact .inl (fun i hi => by_contradiction fun hq =>
      b _ hi (mem_sdiff.mpr ⟨s hi,hq⟩))

theorem thin_bound (hc : Control P Q d) (sub : A ⊆ P) (cv : Within P A)
    (wd : Width A d) :
    A.card ≤ L d + (A ∩ Q).card * (L d + 1) := by
  let R := P \ Q
  let t (k : I) := insert k (sector P R A k)
  have s : A ⊆ topPart R A ∪ ((A ∩ Q).biUnion t) := by
    intro i hi
    by_cases iq : i ∈ Q
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨hi,iq⟩,mem_insert_self _ _⟩)
    have ir : i ∈ R := mem_sdiff.mpr ⟨sub hi,iq⟩
    by_cases it : i ∈ topPart R A
    · exact mem_union_left _ it
    obtain ⟨k,hk,ek⟩ := pay_exists sub cv hi ir it
    obtain ⟨a,b,c⟩ := mem_filter.mp ek
    have kq : k ∈ Q := by_contradiction fun q => b (mem_sdiff.mpr ⟨a,q⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_inter.mpr ⟨hk,kq⟩,
      mem_insert_of_mem (mem_filter.mpr ⟨hi,ir,c⟩)⟩)
  apply ((card_le_card s).trans (card_union_le _ _)).trans
  refine Nat.add_le_add (top_bound (control_swap hc) sub cv wd) (card_biUnion_le.trans ?_)
  have b (k : I) (_ : k ∈ A ∩ Q) : (t k).card ≤ L d + 1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (sector_bound (control_swap hc) sub cv wd k))
  simpa using sum_le_sum b

end IUMedian.Thin
