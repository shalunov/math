import IUPrintedArrowNaturalPartitionStock
import IUPrintedLimitTransferLocationsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
open Set Function Ordinal Order
open ErasureNames
open scoped Classical
noncomputable section
set_option maxHeartbeats 6100000
variable {a : Ordinal.{u}}

abbrev ArrowFiber {p : ℕ} (part : Rank a→Fin p) (s : Fin p) := {r : Rank a // part r=s}

structure ArrowRankPartition (p : ℕ) (A : DegreeCNF a) where
  part : Rank a→Fin p
  place : ∀ s : Fin p,ArrowFiber part s ↪o Rank (arrowHeight p a)
  guard : arrowExceptional p A→∀ s : Fin p,
    (∃ lam : Rank a,lam.1=sums A.exponents ∧ IsSuccLimit lam.1 ∧ ∃ hs : part lam=s,
      TransferCofinal {r | part r=s} lam ∧ (place s ⟨lam,hs⟩).1=arrowGamma p A) ∨
    ∀ r : ArrowFiber part s,(place s r).1≠arrowGamma p A

theorem arrowCofinal_color {p : ℕ} (hp : 0<p) {l : Ordinal.{u}} (f : Rank l→Fin p) :
    ∃ s,∀ x : Rank l,∃ y : Rank l,x≤y ∧ f y=s := by
  by_contra! h
  choose x hx using h
  have hNE : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0,hp⟩,Finset.mem_univ _⟩
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ x hNE
  exact hx (f (x s)) (x s) (hs _ (Finset.mem_univ _)) rfl

theorem arrowSum_isSuccLimit {E : List Ordinal.{u}} (hE : E≠[])
    (hPos : ∀ d∈E,0<d) : IsSuccLimit (sums E) := by
  induction E with
  | nil=>exact False.elim (hE rfl)
  | cons e E ih =>
    cases E with
    | nil =>
      rw [sums_cons,show sums []=0 from rfl,add_zero]
      exact infinitePower_isSuccLimit e (hPos e List.mem_cons_self)
    | cons d E =>
      rw [sums_cons]
      exact Ordinal.isSuccLimit_add _
        (ih (by simp) (fun t ht=>hPos t (List.mem_cons_of_mem _ ht)))

theorem arrowTailExceptional_indices {n p : ℕ} (hp : 2≤p) (hn : n%p=1) (j : Fin n) :
    j.1/p<arrowNatCeil n p ∧
      (j.1%p≠0→j.1/p+1<arrowNatCeil n p) := by
  have hp0 : 0<p := by omega
  have hd0 := Nat.div_add_mod n p
  have hd1 := Nat.div_add_mod j.1 p
  have hm : arrowNatCeil n p=n/p+1 := by simp [arrowNatCeil,hn]
  have hn' : n=p*(n/p)+1 := by omega
  have hj' : j.1≤p*(n/p) := by
    have hh := j.2
    omega
  have hb : j.1/p≤n/p := by
    by_contra! h
    have hx := Nat.mul_lt_mul_of_pos_left h hp0
    omega
  refine ⟨hm ▸ (Nat.lt_succ_of_le hb),fun h=>?_⟩
  rw [hm]
  by_contra! hbad
  have he : j.1/p=n/p := by omega
  rw [he] at hd1
  omega

theorem arrowSameResidue_div_lt {n p : ℕ} {x y : Fin n} (h : x<y) (hr : x.1%p=y.1%p) :
    x.1/p<y.1/p := by
  by_contra! hn
  have hmul := Nat.mul_le_mul_left p hn
  have hX := Nat.div_add_mod x.1 p
  have hY := Nat.div_add_mod y.1 p
  have hp : x.1<y.1 := h
  omega

/-- For nonexceptional heights a short direct palette: a is an
initial segment of p⊙h and the literal stretch has h in each color. -/
theorem arrowPart_nonexceptional (p : ℕ) (hp : 2≤p) (A : DegreeCNF a) (hE : ¬arrowExceptional p A) :
    Nonempty (ArrowRankPartition p A) := by
  let h := arrowHeight p a
  let i := arrowRankInclusion (arrowHeight_ge_scaled p (by omega) a)
  obtain ⟨f,hf⟩ := arrowNaturalMultiple_partition p h
  choose g hg using hf
  let part : Rank a→Fin p := f ∘ i
  let liftFor (s : Fin p) (r : ArrowFiber part s) : range (g s) :=
    ⟨i r.1,(hg s _).mp r.2⟩
  have hi (s : Fin p) : StrictMono (liftFor s) := fun x y h=>i.strictMono h
  exact ⟨⟨part,fun s=> (OrderEmbedding.ofStrictMono (liftFor s) (hi s)).trans (g s).orderIso.symm.toOrderEmbedding,
    fun hk=>False.elim (hE hk)⟩⟩

/-- The only exceptional slot is literal λ in the color containing
one cofinal head fiber; every other color skips the path rank γ. -/
theorem arrowPart_exceptional (p : ℕ) (hp : 2≤p) (A : DegreeCNF a) (hE : arrowExceptional p A) :
    Nonempty (ArrowRankPartition p A) := by
  let l := sums A.exponents
  let γ := arrowGamma p A
  let m := arrowNatCeil A.tail p
  have hp0 : 0<p := by omega
  let zero : Fin p := ⟨0,hp0⟩
  obtain ⟨hDv,hPos,hMod⟩ := hE
  have hc := arrowHeight_divisible_head p A hDv
  obtain ⟨f,hf⟩ := arrowNaturalMultiple_partition p γ
  let up : Rank l ≃o Rank (arrowNaturalMultiple p γ) := arrowRankCast hc.1
  let fL : Rank l→Fin p := f ∘ up
  have hcL (s : Fin p) : ∃ g : Rank γ↪o Rank l,∀ r,fL r=s↔r∈range g := by
    obtain ⟨g,hg⟩ := hf s
    let k : Rank γ↪o Rank l := g.trans up.symm.toOrderEmbedding
    refine ⟨k,fun r=>?_⟩
    change f (up r)=s ↔ _
    rw [hg (up r)]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,by change up.symm (g x)=r; rw [hx,OrderIso.symm_apply_apply]⟩
    · rintro ⟨x,hx⟩
      refine ⟨x,?_⟩
      rw [←hx]
      change g x=up (up.symm (g x))
      rw [OrderIso.apply_symm_apply]
  obtain ⟨t,ht⟩ := arrowCofinal_color hp0 fL
  let e : Fin p ≃ Fin p := Equiv.swap t zero
  have h0 : e t=zero := Equiv.swap_apply_left _ _
  choose g hg using hcL
  let part (r : Rank a) : Fin p :=
    if h : r.1<l then e (fL ⟨r.1,h⟩)
    else ⟨((A.tailDigit r (le_of_not_gt h)).1)%p,Nat.mod_lt _ hp0⟩
  have part_head (r : Rank a) (hr : r.1<l) :
      part r=e (fL ⟨r.1,hr⟩) := by simp only [part,dite_eq_left hr]
  have part_tail (r : Rank a) (hr : l≤r.1) :
      (part r).1=(A.tailDigit r hr).1%p := by simp only [part,dite_eq_right (not_lt_of_ge hr)]
  let liftHead (s : Fin p) (r : ArrowFiber part s) (hr : r.1.1<l) : range (g (e.symm s)) :=
    ⟨⟨r.1.1,hr⟩,(hg _ _).mp (e.injective ((part_head r.1 hr).symm.trans
      (r.2.trans (e.apply_symm_apply s).symm)))⟩
  let m' (s : Fin p) := if s=zero then 0 else 1
  have tail_read (s : Fin p) (r : ArrowFiber part s) (hr : l≤r.1.1) :
      (A.tailDigit r hr).1%p=s.1 := (part_tail _ hr).symm.trans (congrArg Fin.val r.2)
  have tail_bound (s : Fin p) (r : ArrowFiber part s) (hr : l≤r.1.1) :
      (A.tailDigit r hr).1/p+m' s<m := by
    obtain ⟨hb,hb'⟩ := arrowTailExceptional_indices hp hMod (A.tailDigit r hr)
    by_cases hS : s=zero
    · simpa only [m',ite_eq_left hS,Nat.add_zero] using hb
    · rw [show m' s=1 from ite_eq_right hS]
      apply hb'
      rw [tail_read s r hr]
      exact fun hz=>hS (Fin.ext hz)
  let raw (s : Fin p) (r : ArrowFiber part s) : Rank (γ+(m : Ordinal.{u})) :=
    if h : r.1.1<l then rankAppendLeft γ (m : Ordinal.{u}) ((g (e.symm s)).orderIso.symm (liftHead s r h))
    else ⟨γ+((A.tailDigit r.1 (le_of_not_gt h)).1/p+m' s : ℕ),
      add_lt_add_right (Nat.cast_lt.mpr (tail_bound s r (le_of_not_gt h))) γ⟩
  have raw_head (s : Fin p) (r : ArrowFiber part s) (hr : r.1.1<l) :
      raw s r=rankAppendLeft γ (m : Ordinal.{u}) ((g (e.symm s)).orderIso.symm (liftHead s r hr)) := by
    simp only [raw,dite_eq_left hr]
  have raw_tail (s : Fin p) (r : ArrowFiber part s) (hr : l≤r.1.1) :
      (raw s r).1=γ+((A.tailDigit r hr).1/p+m' s : ℕ) := by
    simp only [raw,dite_eq_right (not_lt_of_ge hr)]
  have rawMono (s : Fin p) : StrictMono (raw s) := by
    intro x y hxy
    by_cases hx : x.1.1<l
    · rw [raw_head s x hx]
      by_cases hy : y.1.1<l
      · rw [raw_head s y hy]
        exact (g (e.symm s)).orderIso.symm.strictMono (show liftHead s x hx<liftHead s y hy from hxy)
      · change ((g (e.symm s)).orderIso.symm (liftHead s x hx)).1<(raw s y).1
        rw [raw_tail s y (le_of_not_gt hy)]
        exact (show ((g (e.symm s)).orderIso.symm (liftHead s x hx)).1<γ from
          ((g (e.symm s)).orderIso.symm (liftHead s x hx)).2).trans_le le_self_add
    · have hx' : l≤x.1.1 := le_of_not_gt hx
      have hy' : l≤y.1.1 := hx'.trans hxy.le
      change (raw s x).1<(raw s y).1
      rw [raw_tail s x hx',raw_tail s y hy']
      apply add_lt_add_right
      apply Nat.cast_lt.mpr
      apply Nat.add_lt_add_right
      have hd : A.tailDigit x.1 hx'<A.tailDigit y.1 hy' := by
        apply A.rawTail_strictMono.lt_iff_lt.mp
        rw [A.tailDigit_back,A.tailDigit_back]
        exact hxy
      exact arrowSameResidue_div_lt hd ((tail_read s x hx').trans (tail_read s y hy').symm)
  let place (s : Fin p) := (OrderEmbedding.ofStrictMono (raw s) (rawMono s)).trans
    (arrowRankCast hc.2.symm).toOrderEmbedding
  have readPlace (s : Fin p) (r : ArrowFiber part s) : (place s r).1=(raw s r).1 := arrowRankCast_val hc.2.symm _
  refine ⟨⟨part,place,fun _ s=>?_⟩⟩
  by_cases hS : s=zero
  · subst s
    have hN : 0<A.tail := by
      by_contra! hn
      have hZ : A.tail=0 := Nat.eq_zero_of_le_zero hn
      simp [hZ] at hMod
    let z : Fin A.tail := ⟨0,hN⟩
    let lam := A.rawTail z
    have hLam : lam.1=l := by change l+(0 : Ordinal.{u})=l; rw [add_zero]
    have hl : l≤lam.1 := hLam.symm.le
    have hL0 : part lam=zero := by
      apply Fin.ext
      rw [part_tail _ hl]
      change (A.tailDigit (A.rawTail z) (A.rawTail_lower z)).1%p=0
      rw [A.tailDigit_rawTail]
      exact Nat.zero_mod p
    have hLim : IsSuccLimit lam.1 := by
      rw [hLam]
      exact arrowSum_isSuccLimit (fun he=>by
        have hZero : l=0 := by change sums A.exponents=0; rw [he]; rfl
        exact hPos.ne' hZero) A.positive
    have hCof : TransferCofinal {r | part r=zero} lam := by
      intro r
      have hPre : r.1.1<l := r.2.trans_eq hLam
      obtain ⟨y,hy,hY⟩ := ht ⟨r.1.1,hPre⟩
      let y' : Rank a := ⟨y.1,y.2.trans (show l<a from hLam.symm.trans_lt lam.2)⟩
      have hYY : part y'=zero := by
        rw [part_head y' y.2]
        change e (fL y)=zero
        rw [hY,h0]
      exact ⟨⟨y',hYY⟩,hy,(show y.1<l from y.2).trans_eq hLam.symm⟩
    refine Or.inl ⟨lam,hLam,hLim,hL0,hCof,?_⟩
    rw [readPlace,raw_tail _ _ hl]
    change γ+((A.tailDigit (A.rawTail z) (A.rawTail_lower z)).1/p+m' zero : ℕ)=γ
    rw [A.tailDigit_rawTail]
    simp [z,m']
  · apply Or.inr
    intro r
    rw [readPlace]
    by_cases hr : r.1.1<l
    · rw [raw_head _ _ hr]
      exact ((g (e.symm s)).orderIso.symm (liftHead s r hr)).2.ne
    · rw [raw_tail _ _ (le_of_not_gt hr)]
      have hn : 0<(A.tailDigit r.1 (le_of_not_gt hr)).1/p+m' s := by simp [m',hS]
      have ht : (0 : Ordinal.{u})<((A.tailDigit r.1 (le_of_not_gt hr)).1/p+m' s : ℕ) := by
        simpa only [Nat.cast_zero] using (Nat.cast_lt (α:=Ordinal.{u})).mpr hn
      exact (lt_add_of_pos_right γ ht).ne'

theorem arrowRankPartitions (p : ℕ) (hp : 2≤p) (A : DegreeCNF a) :
    Nonempty (ArrowRankPartition p A) :=
  if h : arrowExceptional p A then arrowPart_exceptional p hp A h
    else arrowPart_nonexceptional p hp A h

end
end InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.arrowRankPartitions
