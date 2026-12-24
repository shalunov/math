import PrintedRawClopenLotteryPrices844

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.ClassHitTests
noncomputable section

theorem originalFairPrefix844 (n : ℕ) (w : Fin n → Bool) :
    fairHaar {x | ∀ i : Fin n, x i = w i} = ((2 : ℝ≥0∞)^n)⁻¹ := by
  classical
  let E (w : Fin n → Bool) : Set Tape := {x | ∀ i : Fin n, x i = w i}
  have hm (w : Fin n → Bool) : MeasurableSet (E w) := by
    have heq : E w = ⋂ i : Fin n, (fun x : Tape => x i) ⁻¹' {w i} := by ext x; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i : Fin n => (continuous_apply (i : ℕ)).measurable (measurableSet_singleton (w i))
  have htrans (v : Fin n → Bool) : fairHaar (E v) = fairHaar (E w) := by
    let a (i : ℕ) : Bool := if h : i < n then decide (v ⟨i,h⟩ ≠ w ⟨i,h⟩) else false
    let T (x : Tape) (i : ℕ) : Bool := if a i then !x i else x i
    have hT : Continuous T := by
      apply continuous_pi
      intro i
      change Continuous (fun z : Tape => if a i then !z i else z i)
      by_cases h : a i
      · simp only [h,ite_true]
        exact (continuous_of_discreteTopology (f := fun b : Bool => !b)).comp (continuous_apply i)
      · simpa [h] using (continuous_apply i : Continuous (fun z : Tape => z i))
    have ht := InvariantsUniversality.JPCube.fairHaar_translate a
    change fairHaar.map T = fairHaar at ht
    have pre : T ⁻¹' E w = E v := by
      ext x
      change (∀ i : Fin n, T x i = w i) ↔ (∀ i : Fin n, x i = v i)
      have he (i : Fin n) : T x i = w i ↔ x i = v i := by
        dsimp [T,a]
        simp only [dite_eq_left i.isLt]
        cases x i <;> cases v i <;> cases w i <;> decide
      exact forall_congr' he
    have ht' := congrArg (fun p : Measure Tape => p (E w)) ht
    rwa [Measure.map_apply hT.measurable (hm w),pre] at ht'
  have hunion : (⋃ v, E v) = univ := by
    ext x
    exact ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ⟨fun i => x i,fun _ => rfl⟩⟩
  have hd : Pairwise (Disjoint on E) := by
    intro v v' hn
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact hn (funext fun i => (hx i).symm.trans (hx' i))
  have htot : 1 = (2 : ℝ≥0∞)^n * fairHaar (E w) := by
    have h := measure_iUnion (μ := fairHaar) hd hm
    rw [hunion,measure_univ,tsum_fintype] at h
    simp_rw [htrans] at h
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,Fintype.card_fin] at h
    simpa [Nat.cast_pow] using h
  have hpow : (2 : ℝ≥0∞)^n ≠ 0 := by positivity
  have hpfin : (2 : ℝ≥0∞)^n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  change fairHaar (E w) = _
  calc
    _ = ((2 : ℝ≥0∞)^n * fairHaar (E w)) * ((2 : ℝ≥0∞)^n)⁻¹ := by
      rw [mul_comm ((2 : ℝ≥0∞)^n), ENNReal.mul_inv_cancel_right hpow hpfin]
    _ = _ := by rw [← htot,one_mul]


def bitCylinder {n : ℕ} (v : Fin n→Bool) : Set Tape := {r | ∀ i : Fin n,r i=v i}

def readBlock (start bits : ℕ) (r : Tape) : Fin bits→Bool := fun i=>r (start+i.val)

theorem bitCylinder_isClopen {n : ℕ} (v : Fin n→Bool) : IsClopen (bitCylinder v) := by
  let p : Word := List.ofFn v
  have eq : bitCylinder v=rawCylinder p := by
    ext r
    change (∀ i : Fin n,r i=v i) ↔ tapePrefix r p.length = p
    have len : p.length=n := List.length_ofFn
    rw [len]
    constructor
    · intro h
      exact congrArg List.ofFn (funext h)
    · intro h i
      have hx := congrArg (fun l : Word=>l[i.val]?) h
      have e : (tapePrefix r n)[i.val]?=some (r i.val) := by
        rw [List.getElem?_eq_getElem (by rw [prefix_length]; exact i.isLt)]
        simp only [tapePrefix,List.getElem_ofFn]
      rw [e,List.getElem?_eq_getElem (show i.val<p.length from len.symm ▸ i.isLt)] at hx
      simpa only [p,List.getElem_ofFn,Option.some.injEq] using hx
  rw [eq]
  exact ⟨rawCylinder_closed _,rawCylinder_open _⟩

theorem bitCylinder_append {n m : ℕ} (v : Fin n→Bool) (w : Fin m→Bool) :
    bitCylinder (Fin.append v w) =
      bitCylinder v ∩ (readBlock n m) ⁻¹' {w} := by
  ext r
  change (∀ i : Fin (n+m),r i=Fin.append v w i) ↔
    (∀ i : Fin n,r i=v i) ∧ readBlock n m r=w
  constructor
  · intro h
    refine ⟨fun i=>?_ ,funext (fun i=>?_)⟩
    · have h' := h (Fin.castAdd m i)
      simpa only [Fin.append_left,Fin.val_castAdd] using h'
    · have h' := h (Fin.natAdd n i)
      simpa only [Fin.append_right,Fin.val_natAdd,readBlock] using h'
  · rintro ⟨a,b⟩ i
    refine Fin.addCases (fun j=>?_ ) (fun j=>?_ ) i
    · simpa only [Fin.append_left,Fin.val_castAdd] using a j
    · simpa only [Fin.append_right,Fin.val_natAdd,readBlock] using congrFun b j

theorem bitCylinder_cross_count {n m : ℕ} (v : Fin n→Bool) (U : Finset (Fin m→Bool)) :
    fairHaar (bitCylinder v∩(readBlock n m)⁻¹' (U : Set (Fin m→Bool))) =
      (U.card : ℝ≥0∞)*((2 : ℝ≥0∞)^(n+m))⁻¹ := by
  let S (w : ↥U) := bitCylinder (Fin.append v w.val)
  have eq : bitCylinder v∩(readBlock n m)⁻¹' (U : Set (Fin m→Bool))=⋃ w,S w := by
    ext r
    simp only [mem_inter_iff,mem_preimage,Finset.mem_coe,mem_iUnion,S,bitCylinder_append,mem_singleton_iff]
    exact ⟨fun ⟨ha,hb⟩=>⟨⟨readBlock n m r,hb⟩,ha,rfl⟩,fun ⟨w,ha,hb⟩=>⟨ha,hb.symm ▸ w.property⟩⟩
  rw [eq,measure_iUnion]
  · simp only [S,bitCylinder,originalFairPrefix844,tsum_fintype,Finset.sum_const,Finset.card_univ,
      Fintype.card_coe,nsmul_eq_mul]
  · intro i j hij
    apply disjoint_left.mpr
    intro r hr hs
    simp only [S,bitCylinder_append] at hr hs
    exact hij (Subtype.ext (hr.2.symm.trans hs.2))
  · exact fun w=>(bitCylinder_isClopen _).1.measurableSet


open scoped Classical

def dyadicMissingBits (L : DyadicOffer) (t : Tape) : Finset (Fin L.1→Bool) :=
  Finset.univ.filter (fun w=>t∉(L.2 w).carrier)

theorem dyadicMissRead_fraction (L : DyadicOffer) (t : Tape) :
    dyadicMissRead L t=(dyadicMissingBits L t).card/(2:ℝ)^L.1 := by
  have e (w : Fin L.1→Bool) :
      bitMiss (L.2 w) t=if t∉(L.2 w).carrier then 1 else 0 := by
    by_cases h : t∈(L.2 w).carrier <;> simp [bitMiss,h]
  simp only [dyadicMissRead,e,←Finset.sum_filter,dyadicMissingBits,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem bitCylinder_dyadic_miss {n : ℕ} (v : Fin n→Bool) (L : DyadicOffer) (t : Tape) :
    fairHaar.real (bitCylinder v∩(readBlock n L.1) ⁻¹'
      (dyadicMissingBits L t : Set (Fin L.1→Bool))) =
    fairHaar.real (bitCylinder v)*dyadicMissRead L t := by
  rw [measureReal_def,bitCylinder_cross_count,measureReal_def,
      show fairHaar (bitCylinder v)=((2:ℝ≥0∞)^n)⁻¹ from originalFairPrefix844 n v,
      dyadicMissRead_fraction]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast]
  rw [pow_add]
  field_simp

abbrev LotteryHistory := List (DyadicOffer×ClopenCode)
abbrev LotteryI := LotteryHistory→DyadicOffer
abbrev LotteryII := LotteryHistory→DyadicOffer→ClopenCode

def lotterySupport (L : DyadicOffer) (C : ClopenCode) : Prop := ∃ w,L.2 w=C

def lotteryEps (n : ℕ) : ℝ := (budget (n+1)).toReal

theorem lotteryEps_pos (n : ℕ) : 0<lotteryEps n := by
  have e : budget (n+1)≠∞ := ENNReal.pow_ne_top (by simp [ENNReal.inv_eq_top])
  exact ENNReal.toReal_pos (budget_pos _).ne.symm e

def legalOffer (n : ℕ) (L : DyadicOffer) : Prop := ∀ t,dyadicMissRead L t<lotteryEps n

def lotteryHistStep (H : LotteryHistory) (L : DyadicOffer) (C : ClopenCode) : LotteryHistory :=
  H++[(L,C)]

def playAgainstLotteryI (s : LotteryI) (C : ℕ→ClopenCode) : ℕ→LotteryHistory
  | 0 => []
  | n+1 => let H := playAgainstLotteryI s C n; lotteryHistStep H (s H) (C n)

def playPrefixLotteryII (s : LotteryII) (V : List DyadicOffer) : LotteryHistory :=
  V.foldl (fun H L=>lotteryHistStep H L (s H L)) []

def offerPrefix (V : ℕ→DyadicOffer) (n : ℕ) : List DyadicOffer :=
  List.ofFn (fun i : Fin n=>V i)

def actualLotteryII (s : LotteryII) (V : ℕ→DyadicOffer) (n : ℕ) : ClopenCode :=
  s (playPrefixLotteryII s (offerPrefix V n)) (V n)

def coversInfinitely (C : ℕ→ClopenCode) : Set Tape :=
  ⋂ n,⋃ k,(C (n+k)).carrier

def legalOfferPrefix (V : List DyadicOffer) : Prop :=
  ∀ i : Fin V.length,legalOffer i.val V[i.val]

def WinningLotteryI {Y : Type*} (q : Tape→QuotientCarrier Y)
    (τ : Measure (QuotientCarrier Y)) (s : LotteryI) : Prop :=
  (∀ C n,(∀ k<n,lotterySupport (s (playAgainstLotteryI s C k)) (C k)) →
    legalOffer n (s (playAgainstLotteryI s C n))) ∧
  ∀ C,(∀ k,lotterySupport (s (playAgainstLotteryI s C k)) (C k)) →
    ClassSmall q τ (coversInfinitely C)

def WinningLotteryII {Y : Type*} (q : Tape→QuotientCarrier Y)
    (τ : Measure (QuotientCarrier Y)) (s : LotteryII) : Prop :=
  (∀ V,legalOfferPrefix V→∀ L,legalOffer V.length L→
    lotterySupport L (s (playPrefixLotteryII s V) L)) ∧
  ∀ V,(∀ n,legalOffer n (V n))→¬ClassSmall q τ (coversInfinitely (actualLotteryII s V))

def LotteryGameDetermined {Y : Type*} (q : Tape→QuotientCarrier Y)
    (τ : Measure (QuotientCarrier Y)) : Prop :=
  (∃ s,WinningLotteryI q τ s) ∨ (∃ s,WinningLotteryII q τ s)

def lotteryCountableGameAlphabet : (DyadicOffer⊕ClopenCode) ↪ ℕ := by
  let : Encodable (DyadicOffer⊕ClopenCode) := Encodable.ofCountable _
  exact ⟨Encodable.encode,Encodable.encode_injective⟩

/-- Pad the bit blocks, not the data: the width of each block is chosen
from the finite history frontier, so no reading of future bits is implicit. -/
def lotteryFrontier (s : LotteryI) : ℕ→Finset LotteryHistory×ℕ
  | 0 => ({[]},0)
  | n+1 =>
    let F := lotteryFrontier s n
    (F.1.biUnion (fun H=>
      Finset.univ.image (fun u : Fin (s H).1→Bool=>lotteryHistStep H (s H) ((s H).2 u))),
      F.2+F.1.sup (fun H=>(s H).1))

def randomLotteryHistory (s : LotteryI) (r : Tape) : ℕ→LotteryHistory
  | 0 => []
  | n+1 =>
    let H := randomLotteryHistory s r n
    let L := s H
    let p := lotteryFrontier s n
    lotteryHistStep H L (L.2 (readBlock p.2 L.1 r))

def randomLotteryReply (s : LotteryI) (r : Tape) (n : ℕ) : ClopenCode :=
  let L := s (randomLotteryHistory s r n)
  L.2 (readBlock (lotteryFrontier s n).2 L.1 r)

theorem randomLotteryHistory_in_frontier (s : LotteryI) (r : Tape) (n : ℕ) :
    randomLotteryHistory s r n∈(lotteryFrontier s n).1 := by
  induction n with
  | zero => exact Finset.mem_singleton_self _
  | succ n ih =>
    let L := s (randomLotteryHistory s r n)
    let w := readBlock (lotteryFrontier s n).2 L.1 r
    exact Finset.mem_biUnion.mpr ⟨_,ih,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩⟩

theorem randomLotteryHistory_eq_prefix (s : LotteryI) (n : ℕ) (r t : Tape)
    (h : ∀ i<(lotteryFrontier s n).2,r i=t i) :
    randomLotteryHistory s r n=randomLotteryHistory s t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let F := lotteryFrontier s n
    let M := F.1.sup (fun H=>(s H).1)
    change ∀ i<F.2+M,r i=t i at h
    have he := ih (fun i hi=>h i (hi.trans_le (Nat.le_add_right _ _)))
    have bnd : (s (randomLotteryHistory s r n)).1≤M :=
      Finset.le_sup (f:=fun H=>(s H).1) (randomLotteryHistory_in_frontier s r n)
    rw [randomLotteryHistory,randomLotteryHistory]
    generalize he' : randomLotteryHistory s t n=H at he ⊢
    rw [he]
    have eblock : readBlock F.2 (s H).1 r=readBlock F.2 (s H).1 t := by
      funext i
      have hi := i.isLt
      rw [he] at bnd
      exact h _ (by omega)
    rw [eblock]

theorem randomLotteryReply_eq_prefix (s : LotteryI) (n : ℕ) (r t : Tape)
    (h : ∀ i<(lotteryFrontier s (n+1)).2,r i=t i) :
    randomLotteryReply s r n=randomLotteryReply s t n := by
  let F := lotteryFrontier s n
  let M := F.1.sup (fun H=>(s H).1)
  change ∀ i<F.2+M,r i=t i at h
  have he := randomLotteryHistory_eq_prefix s n r t (fun i hi=>h i (hi.trans_le (Nat.le_add_right _ _)))
  have bnd : (s (randomLotteryHistory s r n)).1≤M :=
    Finset.le_sup (f:=fun H=>(s H).1) (randomLotteryHistory_in_frontier s r n)
  unfold randomLotteryReply
  generalize he' : randomLotteryHistory s t n=H at he ⊢
  rw [he]
  have eblock : readBlock F.2 (s H).1 r=readBlock F.2 (s H).1 t := by
    funext i
    have hi := i.isLt
    rw [he] at bnd
    exact h _ (by omega)
  exact congrArg (s H).2 eblock

theorem randomLottery_history_replay (s : LotteryI) (r : Tape) (n : ℕ) :
    playAgainstLotteryI s (randomLotteryReply s r) n=randomLotteryHistory s r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [playAgainstLotteryI,ih,randomLotteryHistory]
    rfl

theorem randomLottery_offer_legal {Y : Type*} {q : Tape→QuotientCarrier Y}
    {τ : Measure (QuotientCarrier Y)} {s : LotteryI} (hs : WinningLotteryI q τ s)
    (r : Tape) (n : ℕ) : legalOffer n (s (randomLotteryHistory s r n)) := by
  rw [←randomLottery_history_replay]
  apply hs.1
  intro k hk
  rw [randomLottery_history_replay]
  exact ⟨_,rfl⟩

def randomMissRound (s : LotteryI) (n : ℕ) : Set (Tape×Tape) :=
  {z | z.2∉(randomLotteryReply s z.1 n).carrier}

theorem randomMissRound_open (s : LotteryI) (n : ℕ) : IsOpen (randomMissRound s n) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  let width := (lotteryFrontier s (n+1)).2
  let C := PiNat.cylinder z.1 width
  let V := (randomLotteryReply s z.1 n).carrierᶜ
  have hV : IsOpen V := (randomLotteryReply s z.1 n).carrier_clopen.1.isOpen_compl
  have hC : IsOpen C := PiNat.isOpen_cylinder (E:=fun _ : ℕ=>Bool) _ _
  have hzC : z∈C×ˢV := ⟨PiNat.self_mem_cylinder _ _,hz⟩
  refine mem_of_superset ((hC.prod hV).mem_nhds hzC) (fun r hr=>?_ )
  have e := randomLotteryReply_eq_prefix s n r.1 z.1 (PiNat.mem_cylinder_iff.mp hr.1)
  change r.2∉(randomLotteryReply s r.1 n).carrier
  rw [e]
  exact hr.2


theorem fairHaar_real_bit_partition (n : ℕ) (S : Set Tape) (mS : MeasurableSet S) :
    fairHaar.real S=∑ v : Fin n→Bool,fairHaar.real (bitCylinder v∩S) := by
  let T (v : Fin n→Bool) := bitCylinder v∩S
  have e : S=⋃ v,T v := by
    ext r
    exact ⟨fun hr=>mem_iUnion.mpr ⟨fun i=>r i,fun _=>rfl,hr⟩,
      fun hr=>let ⟨_,h⟩:=mem_iUnion.mp hr;h.2⟩
  have d : Pairwise (Disjoint on T) := by
    intro a b hn
    apply disjoint_left.mpr
    intro r hr hs
    exact hn (funext fun i=>(hr.1 i).symm.trans (hs.1 i))
  calc
    fairHaar.real S = (fairHaar (⋃ v,T v)).toReal := congrArg (fun V=>(fairHaar V).toReal) e
    _ = _ := by
      rw [measure_iUnion d (fun v=>(bitCylinder_isClopen v).1.measurableSet.inter mS),
        tsum_fintype,ENNReal.toReal_sum (fun _ _=>measure_ne_top _ _)]
      rfl

theorem randomMissRound_prefix_budget {Y : Type*} {q : Tape→QuotientCarrier Y}
    {τ : Measure (QuotientCarrier Y)} {s : LotteryI} (hs : WinningLotteryI q τ s)
    (n : ℕ) (t : Tape) (v : Fin (lotteryFrontier s n).2→Bool) :
    fairHaar.real (bitCylinder v ∩ horizontal (randomMissRound s n) t) ≤
    fairHaar.real (bitCylinder v)*lotteryEps n := by
  let k := (lotteryFrontier s n).2
  let r₀ (i : ℕ) : Bool := if h : i<k then v ⟨i,h⟩ else false
  let L := s (randomLotteryHistory s r₀ n)
  have eq : bitCylinder v ∩ horizontal (randomMissRound s n) t =
      bitCylinder v ∩ (readBlock k L.1)⁻¹' (dyadicMissingBits L t : Set (Fin L.1→Bool)) := by
    ext r
    constructor
    · rintro ⟨hr,hm⟩
      have ep : ∀ i<(lotteryFrontier s n).2,r i=r₀ i := fun i hi=>by
        have hi' : i<k := hi
        simp only [r₀,dite_eq_left hi']
        exact hr ⟨i,hi'⟩
      have e := randomLotteryHistory_eq_prefix s n r r₀ ep
      refine ⟨hr,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      change t∉(randomLotteryReply s r n).carrier at hm
      unfold randomLotteryReply at hm
      rw [e] at hm
      exact hm
    · rintro ⟨hr,hm⟩
      have ep : ∀ i<(lotteryFrontier s n).2,r i=r₀ i := fun i hi=>by
        have hi' : i<k := hi
        simp only [r₀,dite_eq_left hi']
        exact hr ⟨i,hi'⟩
      have e := randomLotteryHistory_eq_prefix s n r r₀ ep
      have hm' := (Finset.mem_filter.mp (show readBlock k L.1 r∈dyadicMissingBits L t from hm)).2
      refine ⟨hr,?_⟩
      change t∉(randomLotteryReply s r n).carrier
      unfold randomLotteryReply
      rw [e]
      exact hm'
  rw [eq,bitCylinder_dyadic_miss]
  exact mul_le_mul_of_nonneg_left (randomLottery_offer_legal hs r₀ n t).le measureReal_nonneg

theorem randomMissRound_budget {Y : Type*} {q : Tape→QuotientCarrier Y}
    {τ : Measure (QuotientCarrier Y)} {s : LotteryI} (hs : WinningLotteryI q τ s)
    (n : ℕ) (t : Tape) : fairHaar (horizontal (randomMissRound s n) t)≤budget (n+1) := by
  let M := horizontal (randomMissRound s n) t
  let k := (lotteryFrontier s n).2
  have mM : MeasurableSet M := (randomMissRound_open s n).measurableSet.preimage
    (measurable_id.prodMk measurable_const)
  have hm : fairHaar.real M≤lotteryEps n := by
    rw [fairHaar_real_bit_partition k M mM]
    calc
      (∑ v : Fin k→Bool,fairHaar.real (bitCylinder v∩M))≤
          ∑ v : Fin k→Bool,fairHaar.real (bitCylinder v)*lotteryEps n :=
        Finset.sum_le_sum (fun v _=>randomMissRound_prefix_budget hs n t v)
      _ = lotteryEps n := by
        rw [←Finset.sum_mul]
        have h1 := fairHaar_real_bit_partition k univ MeasurableSet.univ
        simp only [inter_univ] at h1
        have e : fairHaar.real univ=1 := by simp [measureReal_def]
        rw [e] at h1
        rw [←h1,one_mul]
  have hfin : budget (n+1)≠∞ := ENNReal.pow_ne_top (by simp [ENNReal.inv_eq_top])
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hfin).mp hm

theorem budget_geometric_tail (n : ℕ) :
    (∑' k : ℕ,budget (n+k+1))=budget n := by
  have e (k : ℕ) : budget (n+k+1)=budget n*budget k := by
    unfold budget
    rw [←pow_add]
    congr 1
    omega
  have total : (∑' k : ℕ,budget k)=1 := by
    rw [show (fun k=>budget k)=(fun k : ℕ=>(2⁻¹ : ℝ≥0∞)^k*2⁻¹) from by funext k; exact pow_succ _ _]
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  simp only [e,ENNReal.tsum_mul_left,total,mul_one]

def lotteryMissTest {Y : Type*} {q : Tape→QuotientCarrier Y}
    {τ : Measure (QuotientCarrier Y)} {s : LotteryI} (hs : WinningLotteryI q τ s) : RawHitTest where
  levels n := ⋃ k : ℕ,randomMissRound s (n+k)
  open_levels n := isOpen_iUnion (fun k=>randomMissRound_open s (n+k))
  budget_levels n t := by
    have eq : horizontal (⋃ k : ℕ,randomMissRound s (n+k)) t=
        ⋃ k,horizontal (randomMissRound s (n+k)) t := by ext r; simp [horizontal]
    rw [eq]
    exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (fun k=>randomMissRound_budget hs (n+k) t)).trans_eq
      (budget_geometric_tail n))

theorem classSmall_union {Y : Type*} {q : Tape→QuotientCarrier Y}
    {τ : Measure (QuotientCarrier Y)} {D E : Set Tape}
    (hd : ClassSmall q τ D) (he : ClassSmall q τ E) : ClassSmall q τ (D∪E) := by
  unfold ClassSmall at *
  rw [image_union]
  exact measure_union_null hd he

theorem no_winning_lottery_I {Y : Type*} (q : Tape→QuotientCarrier Y) (surj : Surjective q)
    (τ : Measure (QuotientCarrier Y)) [IsProbabilityMeasure τ] (none : NoRawHit q τ) :
    ¬∃ s,WinningLotteryI q τ s := by
  rintro ⟨s,hs⟩
  let N := lotteryMissTest hs
  obtain ⟨r,hr⟩ := (none N).exists
  have hc := hs.2 (randomLotteryReply s r)
    (fun k=>by rw [randomLottery_history_replay]; exact ⟨_,rfl⟩)
  have hcover : univ⊆vertical N.carrier r∪coversInfinitely (randomLotteryReply s r) := by
    intro t _
    by_cases hmiss : t∈vertical N.carrier r
    · exact Or.inl hmiss
    · right
      have eventuallyHit : ∃ n,∀ k,t∈(randomLotteryReply s r (n+k)).carrier := by
        by_contra! hf
        apply hmiss
        apply mem_iInter.mpr
        intro n
        obtain ⟨k,hk⟩ := hf n
        exact mem_iUnion.mpr ⟨k,hk⟩
      obtain ⟨d,hd⟩ := eventuallyHit
      apply mem_iInter.mpr
      intro n
      exact mem_iUnion.mpr ⟨d,Nat.add_comm d n ▸ hd n⟩
  have honly := classSmall_mono (classSmall_union hr hc) hcover
  unfold ClassSmall at honly
  rw [image_univ,range_eq_univ.mpr surj,measure_univ] at honly
  exact one_ne_zero honly


#print axioms bitCylinder_cross_count
#print axioms randomMissRound_open
#print axioms no_winning_lottery_I
end
end InvariantsUniversality.Chapter8.ClassHitTests
