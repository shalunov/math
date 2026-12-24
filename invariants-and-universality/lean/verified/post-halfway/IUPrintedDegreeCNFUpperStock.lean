import IUPrintedDegreeCNFConcatStock
import IUPrintedDegreeCNFTailStock
import IUPrintedDegreeTypedPlacementStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
namespace DegreeOrdinal
open Ordinal Order Set Function
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000

variable {a b : Ordinal.{u}}
local notation "alph" => PrintedForcedAlphabet

def twoKind (k : Bool) : PrintedPairColorType := if k then .good else .incomparable

def twoSymbol (r : Rank a) (k : Bool) : PrintedPairSymbols a :=
  ⟨(r,twoKind k),Or.inl (by cases k <;> simp [twoKind])⟩

private theorem forced_mono {T U : Set (Rank a)} (h : T⊆U) :
    alph T⊆alph U := by
  intro p hp
  refine ⟨h hp.1,fun e=>?_⟩
  obtain ⟨r,hr,e'⟩ := hp.2 e
  exact ⟨r,h hr,e'⟩

/-- Common constructive bound: if b stops in the first i whole
infinite blocks use m=0; otherwise i is the full block count and
the tail placement contributes exactly the finite combinatorial bound. -/
theorem cnf_finite_palette_upper (D : DegreeCNF a) (i m : ℕ)
    (hi : i≤D.exponents.length) (hm : m≤D.tail)
    (hex : (m=0 ∧ b≤start D.exponents i) ∨
      (i=D.exponents.length ∧ b≤sums D.exponents+(m : Ordinal.{u})))
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (cb : Countable (Rank b)) (ca : Countable (Rank a))
    {C : Type v} [Finite C] (q : PrintedPairSymbols a→C) :
    ∃ A∈PrintedPairSpectra N (ActualPrefix M b),PrintedAtMost (2*i+2*m+(2*m-D.tail-1)) (q '' A) := by
  let Es := D.exponents
  let Full := sums Es
  have hb : b≤Full+(m : Ordinal.{u}) := by
    rcases hex with ⟨_,hl⟩|⟨_,hl⟩
    · exact hl.trans (((start_mono Es hi).trans_eq (start_top Es)).trans le_self_add)
    · exact hl
  obtain ⟨T,⟨e⟩,hCard⟩ := printedFinite_forcedAlphabet_count_attained.{u} m D.tail hm
  let t : Fin m ↪o Fin D.tail :=
    OrderEmbedding.ofStrictMono (fun j=>(printedFiniteRankOrderIso D.tail).symm (e.symm (printedFiniteRank m j)).1)
      (fun j k hj=>by
        apply (printedFiniteRankOrderIso D.tail).symm.strictMono
        exact e.symm.strictMono ((printedFiniteRankOrderIso m).strictMono hj))
  have inT (j : Fin m) : printedFiniteRank D.tail (t j)∈T := by
    change printedFiniteRank D.tail ((printedFiniteRankOrderIso D.tail).symm (e.symm (printedFiniteRank m j)).1)∈T
    rw [←printedFiniteRankOrderIso_apply,OrderIso.apply_symm_apply]
    exact (e.symm (printedFiniteRank m j)).2
  let colors (k : Fin Es.length) (u : Rank (width Es k)) : C×C :=
    (q (twoSymbol (D.rawBlock k u) false),q (twoSymbol (D.rawBlock k u) true))
  have one (k : Fin Es.length) := omega_power_successor_partition (Es.get k)
    (D.positive _ (List.get_mem _ _)) (colors k)
  choose key g hc hs hn using one
  let cast (r : Rank b) : Rank (Full+(m : Ordinal.{u})) := ⟨r.1,r.2.trans_le hb⟩
  let put (r : Rank b) := concatThin D g t (cast r)
  have hp : StrictMono put := fun _ _ h=>concatThin_strictMono D g t h
  have hPath (r : Rank b) (_ : 0<r.1) (hL : IsSuccLimit (put r).1) : IsSuccLimit r.1 :=
    concatThin_paths D g t hs (cast r) hL
  obtain ⟨f,mf,red,sub⟩ := printed_degree_typed_placement M N cb ca put hp hPath
  let Z := range (printedPairSymbol N.schedule ∘ printedReductionPair N (ActualPrefix M b) f red)
  let bk (p : Fin i×Bool) : C :=
    let pair := key (Fin.castLE hi p.1)
    if p.2 then pair.2 else pair.1
  let BF := (Finset.univ : Finset (Fin i×Bool)).image bk
  have hB : BF.card≤2*i := Finset.card_image_le.trans (by simp [Fintype.card_prod,Nat.mul_comm])
  let _ : Finite (Rank (D.tail : Ordinal.{u})) := Finite.of_injective (printedFiniteRankOrderIso D.tail).symm
    (printedFiniteRankOrderIso D.tail).symm.injective
  let _ : Finite (PrintedPairSymbols (D.tail : Ordinal.{u})) := Finite.of_injective
    (fun p=> (⟨printedFinitePairDigit D.tail p,printedFinitePairDigit_lt D.tail p⟩ : Fin (3*D.tail-1)))
    (fun _ _ h=>printedFinitePairDigit_injective D.tail (congrArg Fin.val h))
  let F : (alph T).Finite := Set.toFinite _
  let Q := F.toFinset.image (q ∘ tailSymbol D)
  have hQ : Q.card≤2*m+(2*m-D.tail-1) := Finset.card_image_le.trans
    (by rw [←Set.ncard_eq_toFinset_card _ F,hCard])
  refine ⟨Z,⟨f,mf,red,rfl⟩,BF∪Q,?_,?_⟩
  · have le := (Finset.card_union_le BF Q).trans (Nat.add_le_add hB hQ)
    omega
  · rintro _ ⟨p,hpZ,rfl⟩
    have hSpec := sub hpZ
    obtain ⟨r,er⟩ := hSpec.1
    by_cases hr : r.1<Full
    · let x : Rank Full := ⟨r.1,hr⟩
      let j := chooseBlock Es x
      have hj : j.1 < i := by
        rcases hex with ⟨_,hFirst⟩|⟨hLast,_⟩
        · by_contra! h
          exact (r.2.trans_le hFirst).not_ge ((start_mono Es h).trans (chooseBlock_bounds Es x).1)
        · exact hLast ▸ j.2
      have eR : p.1.1=D.rawBlock j (g j (blockOffset Es x)) := by
        change put r=p.1.1 at er
        rw [show put r=concatThin D g t (cast r) from rfl,concatThin_block D g t _ hr] at er
        exact er.symm
      have notBad : p.1.2≠.bad := by
        intro h
        obtain ⟨_,⟨s,es⟩,he⟩ := hSpec.2 h
        have loc : (concatThin D g t (cast s)).1=(concatThin D g t (cast r)).1+1 := by
          change (put s).1=(put r).1+1
          rw [es,er]
          exact he
        exact hr.not_ge (concatThin_adjacent_only_tail D g t hn (cast r) (cast s) loc).1
      have ⟨flag,hflag⟩ : ∃ z : Bool,p.1.2=twoKind z := by
        cases he : p.1.2
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
        · exact (notBad he).elim
      have eP : p=twoSymbol (D.rawBlock j (g j (blockOffset Es x))) flag :=
        Subtype.ext (Prod.ext eR hflag)
      apply Finset.mem_union_left Q
      refine Finset.mem_image.mpr ⟨(⟨j.1,hj⟩,flag),Finset.mem_univ _,?_⟩
      have hkey := hc j (blockOffset Es x)
      have ja : Fin.castLE hi ⟨j.1,hj⟩=j := rfl
      rw [eP]
      cases flag with
      | false =>
        change (key (Fin.castLE hi ⟨j.1,hj⟩)).1=q (twoSymbol (D.rawBlock j (g j (blockOffset Es x))) false)
        rw [ja]
        exact (congrArg Prod.fst hkey).symm
      | true =>
        change (key (Fin.castLE hi ⟨j.1,hj⟩)).2=q (twoSymbol (D.rawBlock j (g j (blockOffset Es x))) true)
        rw [ja]
        exact (congrArg Prod.snd hkey).symm
    · have hS : Full≤p.1.1.1 := by
        rw [←er]
        change Full≤(concatThin D g t (cast r)).1
        rw [concatThin_tail D g t _ (le_of_not_gt hr)]
        exact D.rawTail_lower _
      let p' := readTailSymbol D p hS
      have hSub : tailRankMap D ⁻¹' range put ⊆T := by
        intro z hz
        obtain ⟨s,hz⟩ := hz
        have hFull : Full≤s.1 := by
          by_contra! h
          have hq : (put s).1<Full := by
            change (concatThin D g t (cast s)).1<Full
            rw [concatThin_block D g t _ h]
            exact (blockEmbed Es _ _).2
          rw [hz] at hq
          exact hq.not_ge (D.rawTail_lower _)
        have ht : D.rawTail (t (tailSlotOf (cast s) hFull)) = D.rawTail ((printedFiniteRankOrderIso D.tail).symm z) := by
          change concatThin D g t (cast s)=tailRankMap D z at hz
          rwa [concatThin_tail D g t _ hFull] at hz
        have ht' := D.rawTail_strictMono.injective ht
        have h := inT (tailSlotOf (cast s) hFull)
        rw [ht',←printedFiniteRankOrderIso_apply,OrderIso.apply_symm_apply] at h
        exact h
      have ht' : p'∈alph T := forced_mono hSub (tailForced_down D _ p hS hSpec)
      exact Finset.mem_union_right BF
        (Finset.mem_image.mpr ⟨p',F.mem_toFinset.mpr ht',congrArg q (tailSymbol_back D p hS)⟩)

end
end DegreeOrdinal
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.cnf_finite_palette_upper
