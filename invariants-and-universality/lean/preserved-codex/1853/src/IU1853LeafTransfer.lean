import IU1853FiniteCarrier
import IU1853ProjectionBinding
import IU1853FinalPositive

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- The section and the actual leaves selected in Lemma 3.16.
The ambient matrix has one lift per address. The positive submatrix
keeps the same projection on every cone up to the selected depth. -/
structure ProjectedSection {ι : Type} (a b : ℕ → ℕ) (P : (ι → BinNode) → BinNode → Prop)
    (k : ℕ) (t : BinNode) where
  n : ℕ → ℕ
  X : ℕ → Set BinNode
  seq : SectionSequence a b P k t n X
  l : ℕ
  lower : 2 ≤ l
  split : FiniteSplit ι (splitSchedule a n) l
  y : BinNode
  selected : y ∈ X l
  extendsStem : t <+: y
  q : ℕ
  rank : y.length = b q
  L : ℕ
  depth : L = max l (q+1)
  tall : Tall b y (n L)
  M : ι → Set BinNode
  full : ProjectionBound a (n l) (n L) M
  sampledBound : ProjectionBound (sampled a n) (l+1) (L+1) M
  splitBound : ProjectionBound (splitSchedule a n) l L M
  lift : ∀ i, Set.BijOn (fun x : BinNode => x.take (a (n l))) (M i) {u | u.length = a (n l)}
  N : ι → Set BinNode
  sub : SubBox N M
  coversFirst : Covers (splitSchedule a n) 1 N
  covers : Covers a k N
  positive : BoxIn N {z | P z y}
  level : OnLevel a (n l) (projectTo a (n l) N)
  project : ∀ i, Set.BijOn (fun x : BinNode => x.take (a (n l))) (N i) (projectTo a (n l) N i)
  cones : ∀ d ≤ n l, ∀ i, ∀ u : BinNode, u.length = a d →
    ((∃ x ∈ N i, u <+: x) ↔ ∃ z ∈ projectTo a (n l) N i, u <+: z)

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}

theorem ProjectedSection.goal {k : ℕ} {t : BinNode} (w : ProjectedSection a b P k t) :
    SectionGoal a b P k t :=
  ⟨w.y,⟨w.q,w.rank⟩,w.extendsStem,w.n w.L,w.tall,w.N,
    fun i x hx => w.full.level i x (w.sub i hx),w.covers,w.positive⟩

/-- Apply the finite split to the projected matrix on the sampled
carrier. Every complementary submatrix would be hit by its own
earlier section, so the same matrix supplies the positive leaves. -/
theorem section_goal_projected [Finite ι] [Nonempty ι] (ih : OneHD ι)
    (ha : StrictMono a) (h0 : a 0 = 0) (hb : StrictMono b)
    (hp : Normalized a b P) (hno : NoAvoidProduct a b P) (k : ℕ)
    {t : BinNode} (ht : InTree b t) : Nonempty (ProjectedSection a b P k t) := by
  obtain ⟨n,X,hs⟩ := section_sequence ha hb hp hno k ht
  have hn := hs.2.1
  obtain ⟨l,hl,hsplit⟩ := finite_split_of_oneHD (splitSchedule_strict ha hn) h0 ih
  have hanti := hs.2.2.2.1
  obtain ⟨v,hv,hd⟩ := (hs.2.2.2.2.1 l).2
  obtain ⟨y,hy,_⟩ := hd v hv List.prefix_rfl
  have hyt : InTree b y ∧ t <+: y := by
    have hy0 := hanti (Nat.zero_le l) hy
    rw [hs.2.2.1] at hy0
    exact hy0
  obtain ⟨q,hq⟩ := hyt.1
  let L := max l (q+1)
  have hle : l ≤ L := le_max_left _ _
  have hTall : Tall b y (n L) :=
    hq.trans_lt (hb ((Nat.lt_succ_self q).trans_le ((le_max_right l _).trans (hn.id_le L))))
  obtain ⟨M,hM,hsamp,hbound,hlift⟩ :=
    sampled_projection (ι := ι) ha hn (by omega : 0 < l) hle
  rcases hsplit.on_carrier hbound.level.onTree hbound.covers {z | P z y} with
    ⟨N,hsub,_,hcov,hpos⟩ | ⟨p,hp',r,hr,_,N,hsub,_,hcov,hneg⟩
  · have hc : Covers a (n 1) N := hcov
    have hk : k ≤ n 1 := hs.1.symm.trans_le (hn.monotone (Nat.zero_le _))
    obtain ⟨hlev,hbij,hcones⟩ := hM.submatrix ha hsub
    exact ⟨⟨n,X,hs,l,hl,hsplit,y,hy,hyt.2,q,hq,L,rfl,hTall,M,hM,hsamp,hbound,hlift,
      N,hsub,hcov,hc.mono ha hk,hpos,hlev,hbij,hcones⟩⟩
  · have hroot (i : ι) : (r i).length ≤ a (n p) := by
      rw [hr i]
      cases p with
      | zero => exact ha.monotone (Nat.zero_le _)
      | succ p => exact le_rfl
    have hpl : p+1 ≤ l := hp'
    have hhit (B : ι → Set BinNode) (hB : ∀ i, B i ⊆ M i) (hC : Covers a (n (p+1)) B) :
        Hits a P (n p) y B :=
      hs.2.2.2.2.2 p y (hanti hpl hy) (n L) (hn.monotone (hpl.trans hle)) hTall B
        (fun i z hz => hM.level i z (hB i hz)) hC
    obtain ⟨z,hz,hP⟩ :=
      completed_hits ha hn hroot (hM.covers.mono ha (hn.monotone hpl)) hhit N hsub hcov
    exact (hneg z hz hP).elim

/-- The positive case after normalization, by processing all first-level
nodes of the final coordinate with the projected section construction. -/
theorem normalized_positive {ι : Type} [Finite ι] [Nonempty ι] (ih : OneHD ι)
    {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}
    (ha : StrictMono a) (h0 : a 0 = 0) (hb : StrictMono b)
    (hp : Normalized a b P) (hno : NoAvoidProduct a b P) :
    ∃ (M : ι → Set BinNode) (Y : Set BinNode), OnTree a M ∧ Covers a 1 M ∧
      (∀ y ∈ Y, InTree b y) ∧
      (∀ u : BinNode, u.length = b 1 → ∃ y ∈ Y, u <+: y) ∧
      ∀ y ∈ Y, ∀ z, InProduct M z → P z y := by
  apply positive_assembly ha hb hp
  intro k t ht
  obtain ⟨w⟩ := section_goal_projected ih ha h0 hb hp hno k ht
  exact w.goal

#print axioms ProjectedSection.goal
#print axioms section_goal_projected
#print axioms normalized_positive

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
