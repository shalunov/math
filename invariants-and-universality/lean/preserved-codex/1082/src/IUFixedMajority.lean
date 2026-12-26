import IUFixedGround
import IUFixedMeasure
import IUFixedJoin
import IUFixedParameters
import IUFixedProjection

/-!
# The canonical analytic tables

The threshold is the strict half of the actual Haar measure of the
dyadic cell. The table uses precisely the printed client’s encoding.
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet Mass
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter4.Eggleston hiding Cantor

namespace Calculus
namespace Setup
variable {M : Z} {a : Data Z} (S : Setup M a)
include S

theorem correct (c : Code) {y : Z} (hy : pair c.raw y ∈ a.full) : Correct y c.denote := by
  induction c generalizing y with
  | bit i =>
    rcases (entry hy).2.2 with h | ⟨x,_,_,_,he,_⟩ | ⟨g,_,_,_,he,_⟩
    · exact S.bit_correct i h.2
    · exact (not_bit _ _ (he ▸ (show (Code.bit i).raw ∈ ZFSet.omega from nat_omega i))).elim
    · exact (not_bit _ _ (he ▸ (show (Code.bit i).raw ∈ ZFSet.omega from nat_omega i))).elim
  | neg c ih =>
    rcases (entry hy).2.2 with h | ⟨t,_,v,_,e,hf,row⟩ | ⟨g,_,_,_,e,_⟩
    · exact (not_bit _ _ (S.w ▸ h.1)).elim
    · obtain rfl := (pair_inj.mp e).2
      exact S.neg_correct c (ih hf) row
    · have eq : nat 0 = a.o := (pair_inj.mp e).1
      exact (Nat.zero_ne_one (nat_injective (eq.trans S.o))).elim
  | join b ih =>
    rcases (entry hy).2.2 with h | ⟨t,_,_,_,e,_⟩ | ⟨g,_,f,_,e,sub,all,row⟩
    · exact (not_bit _ _ (S.w ▸ h.1)).elim
    · have eq : nat 1 = a.z := (pair_inj.mp e).1
      exact (Nat.zero_ne_one (nat_injective (eq.trans S.z).symm)).elim
    · have eg : graph (fun i => (b i).raw) = g := (pair_inj.mp e).2
      subst g
      intro n s q
      rw [row _ (S.wn _) _ (S.frac q),Code.denote]
      refine S.join_iff (fun i => (b i).denote) (fun i => (b i).measurable) ?_ _ _
      intro l t u
      constructor
      · rintro ⟨i,hi,x,_,v,_,hx,hv,h⟩
        obtain ⟨j,rfl⟩ := S.index hi
        obtain rfl := (mem_graph _ j x).mp hx
        exact ⟨j,(ih j (sub _ hv) t u).mp h⟩
      · rintro ⟨i,h⟩
        obtain ⟨x,hx,v,hv,he,hf⟩ := all _ (S.wn i)
        obtain rfl := (mem_graph _ i x).mp he
        exact ⟨_,S.wn i,_,hx,v,hv,he,hf,(ih i (sub _ hf) t u).mpr h⟩

end Setup

def half : Frac := ⟨1,2,by decide⟩

theorem half_iff {U : Set Cantor} {y} (h : Correct y U) {n : ℕ} (s : Fin n → Bool) :
    pair (nat (Dyadic.number s)) half.code ∈ y ↔
      fairHaar.real (cantorPrefixObservations.cell n (Dyadic.pad s)) / 2 <
        fairHaar.real (cantorPrefixObservations.cell n (Dyadic.pad s) ∩ U) := by
  have hp := lt_of_le_of_ne MeasureTheory.measureReal_nonneg
    (Ne.symm (haar_prefix_real_ne_zero n (Dyadic.pad s)))
  have hv : half.val = 1 / 2 := by norm_num [half,Frac.val]
  have ne : half ≠ Mass.zero := fun he => Nat.one_ne_zero (congrArg Frac.a he)
  rw [h s half,Below,or_iff_right ne,hv,probability,lt_div_iff₀ hp]
  ring_nf

def query (w D Y F S halfCode : Tm) : Fm :=
  Eb D fun x => Eb w fun k => both (equal (arg 0) (pack x k))
    (both (member k S) (Eb Y fun v => both (member (pack x v) F) (member (pack k halfCode) v)))

theorem majority_table {M : Z} {a : Data Z} (B : Setup M a)
    (ground : ∀ c : Code, c.raw ∈ M → c.raw ∈ a.D) {S : Z}
    (hS : S ∈ M) (words : ∀ k, nat k ∈ S ↔ ∃ (n : ℕ) (s : Fin n → Bool), Dyadic.number s = k) :
    ∃ T ∈ M, ∀ c : Code, c.raw ∈ M → ∀ k, pair c.raw (nat k) ∈ T ↔ Dyadic.majority c.denote k := by
  let test (z : Z) := ∃ x ∈ a.D, ∃ k ∈ a.w, z = pair x k ∧ k ∈ S ∧
    ∃ v ∈ a.Y, pair x v ∈ a.full ∧ pair k half.code ∈ v
  have hh := B.ops.transitive.mem_trans (B.frac half) B.memQ
  have h := B.ops.transfer
    (query (arg 1) (arg 2) (arg 3) (arg 4) (arg 5) (arg 6) 0) (by decide)
    [a.w,a.D,a.Y,a.full,S,half.code]
    (by simp [B.memw,B.memD,B.memY,B.full_mem,hS,hh])
    (B.ops.prod B.memD B.memw) test (fun _ _ => Iff.rfl)
  refine ⟨_,h,fun c hc k => ?_⟩
  rw [mem_sep,and_iff_right (pair_mem_prod.mpr ⟨ground c hc,B.wn k⟩)]
  constructor
  · rintro ⟨x,_,u,_,e,hu,v,_,hv,hq⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨n,s,rfl⟩ := (words k).mp hu
    exact ⟨n,s,rfl,(half_iff (B.correct c hv) s).mp hq⟩
  · rintro ⟨n,s,rfl,hs⟩
    obtain ⟨v,hv⟩ := B.total c (ground c hc)
    exact ⟨_,ground c hc,_,B.wn _,rfl,(words _).mpr ⟨n,s,rfl⟩,v,(Setup.entry hv).2.1,hv,
      (half_iff (B.correct c hv) s).mpr hs⟩

end Calculus

theorem analytic_of_sentences {M : ZFSet.{0}} (P : InternalForcing M)
    (hM : ModelsGround M) (tr : M.IsTransitive) (hw : ZFSet.omega ∈ M)
    (ht : ∀ s ∈ tableSentences, s.Realize M [])
    (hs : ∀ s ∈ sliceSentences, s.Realize M [])
    (hr : ∀ s ∈ rawSentences, s.Realize M [])
    (hp : ∀ s ∈ prefixSentences, s.Realize M [])
    (hg : ∀ s ∈ graphSentences, s.Realize M []) :
    RandomRaw.carrier M ∈ M ∧ RandomRaw.order M ∈ M ∧ ∃ L ∈ M, RandomRaw.Labels M L := by
  have B := bounded_ground tr hM ht hs hw
  obtain ⟨a,H,g⟩ := Calculus.parameters P hM B hr hp
  obtain ⟨S,hS,words,_⟩ :=
    prefix_of_sentences P hM hp (fun s h => hr s (List.mem_append.mpr (.inl h))) hw
  obtain ⟨T,hT,spec⟩ := Calculus.majority_table H g hS words
  exact projection P hM B hr hg hT spec

end IU1082.Conventional
