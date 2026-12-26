import IU1083Statement

/-! The actual ground product roster and the perfect family. -/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M N : Z} {c d : Cantor}

theorem merge {x : Cantor} {s t : Word} (hs : x ∈ wordCylinder s)
    (ht : x ∈ wordCylinder t) :
    ∃ r : Word, x ∈ wordCylinder r ∧ s <+: r ∧ t <+: r := by
  rcases prefix_or_prefix_of_mem_wordCylinder hs ht with h | h
  · exact ⟨_,ht,h,List.prefix_refl _⟩
  · exact ⟨_,hs,List.prefix_refl _,h⟩

theorem Cohen.generic (B : Base M) (hc : Cohen M c) : Generic B.P (branch c) where
  nonempty := ⟨node [],branch_iff.mpr (by simp)⟩
  directed := by
    rintro p q ⟨s,rfl,hs⟩ ⟨t,rfl,ht⟩
    obtain ⟨r,hr,h,k⟩ := merge hs ht
    exact ⟨node r,branch_iff.mpr hr,order_iff.mpr h,order_iff.mpr k⟩
  upward := by
    rintro p q ⟨s,rfl,hs⟩ h
    obtain ⟨t,rfl⟩ := nodes q
    exact branch_iff.mpr ((order_iff.mp h).wordCylinder_subset hs)
  meets := by
    intro D hD hsub hd
    obtain ⟨s,hs,h⟩ := hc D hD hsub (by
      intro t
      obtain ⟨p,hp,h⟩ := hd (node t)
      obtain ⟨s,rfl⟩ := nodes p
      exact ⟨_,order_iff.mp hp,h⟩)
    exact ⟨node s,branch_iff.mpr hs,h⟩

def pairTag (s t : Word) := pair (tag s) (tag t)
def square := prod words words
def Refines (D : Z) : Prop := ∀ s t : Word, ∃ a b : Word,
  s <+: a ∧ t <+: b ∧ pairTag a b ∈ D
def hit (D : Z) : Set (Cantor × Cantor) := {p | ∃ s t : Word,
  p.1 ∈ wordCylinder s ∧ p.2 ∈ wordCylinder t ∧ pairTag s t ∈ D}
def Mutual (M : Z) (c d : Cantor) : Prop :=
  ∀ D ∈ M, D ⊆ square → Refines D → (c,d) ∈ hit D

theorem rect_basis {U : Set (Cantor × Cantor)} (h : IsOpen U) (ne : U.Nonempty) :
    ∃ s t : Word, wordCylinder s ×ˢ wordCylinder t ⊆ U := by
  obtain ⟨⟨x,y⟩,hxy⟩ := ne
  obtain ⟨u,v,hu,hv,hx,hy,k⟩ := isOpen_prod_iff.mp h x y hxy
  obtain ⟨s,_,hs⟩ := exists_wordCylinder_subset_of_mem_nhds (hu.mem_nhds hx)
  obtain ⟨t,_,ht⟩ := exists_wordCylinder_subset_of_mem_nhds (hv.mem_nhds hy)
  exact ⟨_,_,(Set.prod_mono hs ht).trans k⟩

theorem hit_open (D : Z) : IsOpen (hit D) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro p ⟨s,t,hs,ht,h⟩
  exact ⟨_,fun _ k => ⟨s,t,k.1,k.2,h⟩,(isOpen_wordCylinder s).prod (isOpen_wordCylinder t),hs,ht⟩

theorem hit_dense {D : Z} (h : Refines D) : Dense (hit D) := by
  apply dense_iff_inter_open.mpr
  intro U ho hn
  obtain ⟨s,t,k⟩ := rect_basis ho hn
  obtain ⟨a,b,ha,hb,e⟩ := h s t
  obtain ⟨x,hx⟩ := wordCylinder_nonempty a
  obtain ⟨y,hy⟩ := wordCylinder_nonempty b
  exact ⟨(x,y),k ⟨ha.wordCylinder_subset hx,hb.wordCylinder_subset hy⟩,a,b,hx,hy,e⟩

def outside : Set (Cantor × Cantor) := (Set.diagonal Cantor)ᶜ

theorem outside_dense : Dense outside := by
  apply dense_iff_inter_open.mpr
  intro U ho hn
  obtain ⟨s,t,k⟩ := rect_basis ho hn
  let x := prependWord s (fun _ => false)
  let y := prependWord t (fun _ => !(x t.length))
  refine ⟨(x,y),k ⟨prependWord_mem_wordCylinder s (fun _ => false),
    prependWord_mem_wordCylinder t (fun _ => !(x t.length))⟩,?_⟩
  change x ≠ y
  intro e
  have h := congrFun e t.length
  unfold y at h
  rw [prependWord_apply_length] at h
  cases he : x t.length <;> simp [he] at h

def tape (x : Cantor) : Cantor := fun n => x n.unpair.1

theorem tape_cont : Continuous tape :=
  continuous_pi fun n => continuous_apply n.unpair.1

def layers (U : ℕ → Set (Cantor × Cantor)) : ℕ → Set (Cantor × Cantor)
  | 0 => outside ∩ U 0
  | n+1 => layers U n ∩ U (n+1)

theorem layer_spec (U : ℕ → Set (Cantor × Cantor))
    (ho : ∀ n, IsOpen (U n)) (hd : ∀ n, Dense (U n)) (n : ℕ) :
    IsOpen (layers U n) ∧ Dense (layers U n) ∧ layers U n ⊆ outside ∧
      ∀ m ≤ n, layers U n ⊆ U m := by
  induction n with
  | zero =>
    have h : IsOpen outside := isClosed_diagonal.isOpen_compl
    exact ⟨h.inter (ho _), outside_dense.inter_of_isOpen_left (hd _) h,
      Set.inter_subset_left,fun m hm => by
        rw [Nat.eq_zero_of_le_zero hm]; exact Set.inter_subset_right⟩
  | succ n ih =>
    rw [layers]
    refine ⟨ih.1.inter (ho _),ih.2.1.inter_of_isOpen_left (hd _) ih.1,
      Set.inter_subset_left.trans ih.2.2.1,fun m hm => ?_⟩
    rcases Nat.eq_or_lt_of_le hm with rfl | h
    · exact Set.inter_subset_right
    · exact Set.inter_subset_left.trans (ih.2.2.2 _ (Nat.le_of_lt_succ h))

theorem perfect (B : Base M) :
    ∃ C : Cantor → Cantor, Continuous C ∧ Function.Injective C ∧
      ∀ x y, x ≠ y → Mutual M (C x) (C y) := by
  let I := {D : ↥M // D.val ⊆ square ∧ Refines D.val}
  have hsq : square ∈ M := (B.model.checkFragment B.P).prod B.nodes_in B.nodes_in
  let : Nonempty I := ⟨⟨⟨square,hsq⟩,fun _ h => h,fun s t =>
    ⟨s,t,List.prefix_refl _,List.prefix_refl _,pair_mem_prod.mpr ⟨tag_mem s,tag_mem t⟩⟩⟩⟩
  let : Countable (↥M) := B.count
  obtain ⟨e,he⟩ := exists_surjective_nat I
  let U n := hit (e n).val.val
  have L := layer_spec U (fun n => hit_open _) (fun n => hit_dense (e n).property.2)
  obtain ⟨ψ,hψ,h,_⟩ := TauCeti.exists_continuous_odometerRel_hom_orientedHJ
    (J := Set.univ) (fun p => ⟨p,Set.mem_univ _,List.prefix_refl _,List.prefix_refl _⟩)
    (fun n => (L n).1) (fun n => (L n).2.1)
  have land (x y : Cantor) (hne : x ≠ y) (m : ℕ) :
      (ψ (tape x),ψ (tape y)) ∈ outside ∩ U m := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have v := h (Nat.pair i m) (tape x) (tape y) (by simpa [tape] using hi)
    exact ⟨(L _).2.2.1 v,(L _).2.2.2 m (Nat.right_le_pair i m) v⟩
  refine ⟨ψ ∘ tape,hψ.comp tape_cont,fun x y e' =>
    by_contra fun hx => (land x y hx 0).1 e',?_⟩
  intro x y hxy D hD hs hr
  obtain ⟨n,hn⟩ := he ⟨⟨D,hD⟩,hs,hr⟩
  have k := (land x y hxy n).2
  unfold U at k
  rw [hn] at k
  exact k

end IU1083
