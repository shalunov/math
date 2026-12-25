import Protect
import Placement
import Blocks

open Set Function Filter
open scoped Topology

namespace LS

variable {J : Type} {Y : Type*} {f : X J → Y} {p : Prop}

/-- The sums contain the range of F. All conditions hold simultaneously on
one clopen set W of base points, including constant value in the flat case. -/
structure Stage (Q : Plan f p) where
  s : Finset (X J)
  q : Placement Q s
  cl : IsClopen q.W
  F : X J → X J
  mem : ∀ x, F x ∈ s
  flat : p → ∀ x a, a ∈ q.W → f (a + F x) = f a

namespace Stage
variable {Q : Plan f p}

theorem initial (Q : Plan f p) : ∃ r : Stage Q, ∀ x, r.F x = 0 := by
  classical
  obtain ⟨x,hx⟩ := Q.patch.2
  obtain ⟨B,⟨hB,hxB⟩,hBU⟩ := (nhds_basis_isClopen x).mem_iff.mp (Q.patch.1.mem_nhds hx)
  have hcov : Covers {0} B Q.U := by
    intro z hz a ha
    rw [Finset.mem_singleton.mp hz, add_zero]
    exact hBU ha
  let l : Placement Q {0} :=
    ⟨B, Ledger.empty _ _, Ledger.empty _ _, ⟨hB.isOpen, x,hxB⟩, hcov,
      fun _ hi => (Finset.notMem_empty _ hi).elim,
      fun _ hi => (Finset.notMem_empty _ hi).elim,
      fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  exact ⟨⟨{0},l,hB,fun _ => 0,fun _ => Finset.mem_singleton_self _,
    fun _ _ a _ => by rw [add_zero]⟩, fun _ => rfl⟩

/-- One bit split with persistent column and cell assignments. -/
structure Step (r r' : Stage Q) (u : (J × ℕ) × ℕ) (t : X J) : Prop where
  cols : r.q.A.Ext r'.q.A
  cells : r.q.D.Ext r'.q.D
  assigned : u.1 ∈ r'.q.D.keys
  supp : t ∈ H (r'.q.D.val u.1)
  small : ∀ a ∈ r'.q.W, ∀ b ∈ r'.q.W, a u.1 u.2 = b u.1 u.2
  nest : ∀ a ∈ r'.q.W, a ∈ r.q.W ∧ a + t ∈ r.q.W
  witness : ∃ d ∈ r'.q.D.val u.1, ∃ k, t d k ≠ 0 ∧
    ∀ a ∈ r'.q.W, ∀ b ∈ r'.q.W, a d k = b d k
  sum : ∀ x, r'.F x = r.F x + (if x u.1 u.2 = 0 then 0 else t)
  sep : ¬p → ∀ x a, a ∈ r'.q.W → ∀ b ∈ r'.q.W, f (a + r.F x + t) ≠ f (b + r.F x)

theorem Step.mark {r r' : Stage Q} {u : (J × ℕ) × ℕ} {t : X J} (st : Step r r' u t)
    (a : X J) (ha : a ∈ r'.q.W) (b : X J) (hb : b ∈ r'.q.W) :
    ∃ d ∈ r'.q.D.val u.1, (a + t) d ≠ b d := by
  obtain ⟨d,hd,k,hk,hfix⟩ := st.witness
  refine ⟨d,hd,fun he => hk ?_⟩
  have h : a d k + t d k = b d k := congrFun he k
  rw [hfix _ ha _ hb] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem extend (hJ : Finite J → Subsingleton J) (u : (J × ℕ) × ℕ) (r : Stage Q) :
    ∃ r' t, Step r r' u t := by
  classical
  have hs : r.s.Nonempty := ⟨_, r.mem 0⟩
  obtain ⟨l, hl, hA, hD, hc⟩ := r.q.prepare hJ hs u.1
  obtain ⟨t, ht, V, hV, hVW, hshift, hflat, hsep⟩ :=
    Q.split r.s l.W (l.D.val u.1) hs l.patch (l.cells _ hc)
  obtain ⟨B,hB,hne,hBV,hsmall,hmark⟩ := protect t ht u hV
  let s' := r.s ∪ r.s.image (fun z => z + t.val)
  have keep {U : Set (X J)} (h : Covers r.s l.W U) : Covers s' B U := by
    intro z hz a ha
    rcases Finset.mem_union.mp hz with hz | hz
    · exact h z hz a (hVW (hBV ha))
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [← add_assoc, add_right_comm]
    exact h w hw _ (hshift _ (hBV ha))
  let l' : Placement Q s' := ⟨B,l.A,l.D,⟨hB.isOpen,hne⟩,keep l.base,
    fun j hj => keep (l.cols j hj), fun c h => keep (l.cells c h), l.owner⟩
  let G (x : X J) := r.F x + (if x u.1 u.2 = 0 then 0 else t.val)
  have hm (x) : G x ∈ s' := by
    apply Finset.mem_union.mpr
    unfold G
    split
    · rw [add_zero]
      exact Or.inl (r.mem x)
    · exact Or.inr (Finset.mem_image_of_mem _ (r.mem x))
  have heq (hp : p) (x a) (ha : a ∈ B) : f (a + G x) = f a := by
    have he := r.flat hp x a (hl (hVW (hBV ha)))
    unfold G
    split
    · rw [add_zero, he]
    · rw [← add_assoc, hflat hp _ (r.mem x) _ (hBV ha), he]
  let r' : Stage Q := ⟨s',l',hB,G,hm,heq⟩
  exact ⟨r',t.val,hA,hD,hc,t.property,hsmall,
    fun a ha => ⟨hl (hVW (hBV ha)),hl (hshift a (hBV ha))⟩, hmark,
    fun _ => rfl, fun hp x a ha b hb => hsep hp _ (r.mem x) a (hBV ha) b (hBV hb)⟩

end Stage

/-- Run the finite construction along the enumeration of input bits. The same
enumeration is used for the shrinking output coordinates. -/
theorem fusion [Countable J] [Nonempty J] [TopologicalSpace Y] [T2Space Y]
    (hf : Continuous f) (hJ : Finite J → Subsingleton J) (Q : Plan f p) :
    Conclusion f := by
  classical
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := (J × ℕ) × ℕ)
  obtain ⟨r₀, hr₀⟩ := Stage.initial Q
  choose next shift hs using fun (n : ℕ) (r : Stage Q) => Stage.extend hJ (e n) r
  let r : ℕ → Stage Q := Nat.rec r₀ next
  let t (n : ℕ) := shift n (r n)
  have step (n : ℕ) : Stage.Step (r n) (r (n+1)) (e n) (t n) := hs n (r n)
  have assigned (c : J × ℕ) : ∃ n, c ∈ (r n).q.D.keys := by
    obtain ⟨i,hi⟩ := e.surjective (c,0)
    exact ⟨i+1,by simpa only [hi] using (step i).assigned⟩
  obtain ⟨A,D,hA,hD,ho,hd⟩ := Placement.limit (s := fun n => (r n).s) (fun n => (r n).q)
    (fun n => (step n).cols) (fun n => (step n).cells) assigned
  have stable (n : ℕ) : D (e n).1 = (r (n+1)).q.D.val (e n).1 :=
    hd (n+1) _ (step n).assigned
  refine finish hf p A D hA hD ho e (fun n => (r n).q.W) (fun n => (r n).F) t
    (fun n => (r n).cl) (fun n => (r n).q.patch.2)
    (fun n => (step n).small) (fun n => (step n).nest) ?_ ?_ hr₀
    (fun n => (step n).sum) (fun hp n => (r n).flat hp) (fun hp n => (step n).sep hp)
  · intro n
    rw [stable n]
    exact (step n).mark
  · intro n
    rw [stable n]
    exact (step n).supp

end LS
