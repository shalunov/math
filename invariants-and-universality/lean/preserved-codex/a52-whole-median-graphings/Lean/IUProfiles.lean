import IUCharge

/-!
A profile is a family of charges on a common retained coordinate set.
We iterate the positive contractions before normalizing. Thus there is
no need to construct a sequence of quotient cube complexes.
-/
noncomputable section
open scoped Classical
open Finset MedianCore.Chains
namespace IUMedian.Thin
variable {I : Type*} [PartialOrder I] {P A : Finset I} {d n : ℕ} {h k : I}

variable {Q R J K : Finset I} {U : Finset I → I → ℕ}

def err (d : ℕ) : ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun n e => loss d ((L d + 1)^n) e)

def recover (d : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ → ℕ) (fun t => t)
    (fun _ prev t => prev (L d + t * (L d + 1)))

structure Profile (P : Finset I) (d n : ℕ) (Q : Finset I) (U : Finset I → I → ℕ) : Prop where
  sub : Q ⊆ P
  cap : ∀ J, Ideal P d J → ∀ h ∈ Q, U J h ≤ (L d + 1)^n
  zero : ∀ J, Ideal P d J → ∀ h ∈ Q, h ∉ J → U J h = 0
  mono : ∀ J K, Ideal P d J → Ideal P d K → J ⊆ K → ∀ h ∈ Q, U J h ≤ U K h
  lip : ∀ J K, Ideal P d J → Ideal P d K → J ⊆ K →
    ∑ h ∈ Q, U K h ≤ (∑ h ∈ Q, U J h) + (L d)^n * (K \ J).card
  rich : ∀ J, Ideal P d J →
    (J ∩ Q).card * (L d + 1)^n ≤ (∑ h ∈ Q, U J h) + err d n
  back : ∀ J K, Ideal P d J → Ideal P d K → ∀ t, ((J \ K) ∩ Q).card ≤ t →
    (J \ K).card ≤ recover d n t

theorem plain (P : Finset I) (d : ℕ) : Profile P d 0 P (full 1) := by
  refine ⟨Subset.refl _,?_,?_,?_,?_,?_,?_⟩
  · intro J _ h _
    unfold full
    split <;> simp
  · intro J _ h _ e
    simp [full,e]
  · intro J K _ _ s h _
    by_cases t : h ∈ J <;> simp [full,t,show h ∈ J → h ∈ K from fun a => s a]
  · intro J K hj hk s
    rw [full_sum,full_sum, inter_eq_left.mpr hj.1,inter_eq_left.mpr hk.1]
    have := card_sdiff_add_card_eq_card s
    simp only [pow_zero,one_mul,mul_one]
    omega
  · intro J _
    simp [err,full_sum]
  · intro J K hj _ t e
    rwa [inter_eq_left.mpr (Subset.trans sdiff_subset hj.1)] at e

theorem next (hp : Profile P d n Q U) (hs : Narrow Q d)
    (sr : R ⊆ Q) (hc : Control Q R d) :
    Profile P d (n+1) R (fun J => thin Q R d ((L d + 1)^n) (U J)) := by
  refine ⟨sr.trans hp.sub,?_,?_,?_,?_,?_,?_⟩
  · intro J _ h _
    rw [pow_succ']
    exact min_le_left _ _
  · intro J hj h hh t
    have l : h ∉ J ∩ Q := fun e => t (mem_inter.mp e).1
    exact thin_zero (hj.slice hp.sub) (fun k hk e => hp.zero J hj k hk
      (fun a => e (mem_inter.mpr ⟨a,hk⟩))) (sr hh) l
  · intro J K hj hk s h hh
    exact thin_inc (hp.mono _ _ hj hk s) _ (sr hh)
  · intro J K hj hk s
    rw [pow_succ',mul_assoc]
    exact contract hc hs sr (hp.mono _ _ hj hk s) (hp.lip _ _ hj hk s) _
  · intro J hj
    have v := deficit hc hs sr (hj.slice hp.sub) (hp.cap J hj)
      (fun k hk e => hp.zero J hj k hk (fun a => e (mem_inter.mpr ⟨a,hk⟩))) (hp.rich J hj)
    rw [inter_assoc,inter_eq_right.mpr sr] at v
    rwa [pow_succ',err]
  · intro J K hj hk t e
    rw [recover]
    apply hp.back J K hj hk
    have cv : Within Q ((J \ K) ∩ Q) := by
      intro a ha b hb z hz l u
      exact mem_inter.mpr ⟨hj.diff hk a (mem_inter.mp ha).1 b
        (mem_inter.mp hb).1 z (hp.sub hz) l u,hz⟩
    have b := thin_bound hc inter_subset_right cv
      (hj.2.1.mono (Subset.trans inter_subset_left sdiff_subset))
    rw [inter_assoc,inter_eq_right.mpr sr] at b
    exact b.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _)

theorem iterate (hs : Narrow P d) (n : ℕ) : ∃ Q U, Profile P d n Q U := by
  induction n with
  | zero => exact ⟨_,_,plain P d⟩
  | succ n ih =>
    obtain ⟨Q,U,hp⟩ := ih
    obtain ⟨R,sr,hc⟩ := controlled (hs.mono hp.sub)
    exact ⟨_,_,next hp (hs.mono hp.sub) sr hc⟩

end IUMedian.Thin
