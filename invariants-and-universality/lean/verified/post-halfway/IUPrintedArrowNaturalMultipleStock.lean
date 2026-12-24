import IUPrintedArrowCoeffStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000

def arrowExpand {a : Ordinal.{u}} (A : DegreeCNF a) : List Ordinal.{u} :=
  A.exponents++List.replicate A.tail 0

theorem arrowExpand_sum {a : Ordinal.{u}} (A : DegreeCNF a) : sums (arrowExpand A)=a := by
  rw [arrowExpand,sums_append,sums_replicate,opow_zero,one_mul,A.height]

theorem arrowExpand_pairwise {a : Ordinal.{u}} (A : DegreeCNF a) : (arrowExpand A).Pairwise (·≥·) := by
  rw [arrowExpand,List.pairwise_append]
  exact ⟨A.descending,List.pairwise_replicate.mpr (.inr le_rfl),fun d _ q hq=>
    (List.mem_replicate.mp hq).2.symm ▸ zero_le⟩

def arrowCanon (a : Ordinal.{u}) : List Ordinal.{u} := arrowExpand (degreeCNF_exists a).some

theorem arrowCanon_sum (a : Ordinal.{u}) : sums (arrowCanon a)=a := arrowExpand_sum _

theorem arrowCanon_pairwise (a : Ordinal.{u}) : (arrowCanon a).Pairwise (·≥·) := arrowExpand_pairwise _

theorem arrowCanon_sums {E : List Ordinal.{u}} (hE : E.Pairwise (·≥·)) :
    arrowCanon (sums E)=E :=
  arrow_sums_injective_sorted (arrowCanon_pairwise _) hE (arrowCanon_sum _)

def arrowRepeat (p : ℕ) (E : List Ordinal.{u}) : List Ordinal.{u} :=
  E.flatMap (fun e=>List.replicate p e)

theorem arrowRepeat_pairwise (p : ℕ) {E : List Ordinal.{u}} (hE : E.Pairwise (·≥·)) :
    (arrowRepeat p E).Pairwise (·≥·) :=
by
  refine List.pairwise_flatMap.mpr ⟨fun _ _=>List.pairwise_replicate.mpr (.inr le_rfl),?_⟩
  apply hE.imp
  intro a b h x hx y hy
  rw [(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2]
  exact h

theorem arrowRepeat_count (p : ℕ) (E : List Ordinal.{u}) (d : Ordinal.{u}) :
    (arrowRepeat p E).count d=p*E.count d := by
  induction E with
  | nil=>simp [arrowRepeat]
  | cons e E ih =>
    change (List.replicate p e++arrowRepeat p E).count d=p*(e::E).count d
    rw [List.count_append,ih]
    by_cases he : e=d <;> simp [List.count_replicate,he,Nat.mul_add,Nat.add_comm]

/-- A natural multiple, intrinsically defined by multiplying every
expanded Cantor coefficient by the same finite p. -/
def arrowNaturalMultiple (p : ℕ) (a : Ordinal.{u}) : Ordinal.{u} :=
  sums (arrowRepeat p (arrowCanon a))

theorem arrowNaturalMultiple_coeff (p : ℕ) (a e : Ordinal.{u}) :
    (arrowCanon (arrowNaturalMultiple p a)).count e=p*(arrowCanon a).count e := by
  rw [arrowNaturalMultiple,arrowCanon_sums (arrowRepeat_pairwise p (arrowCanon_pairwise a)),arrowRepeat_count]

theorem arrowNaturalMultiple_strict (p : ℕ) (hp : 0<p) :
    StrictMono (arrowNaturalMultiple p : Ordinal.{u}→Ordinal.{u}) := by
  intro x y h
  have h' : ArrowCoeffLT (arrowCanon x) (arrowCanon y) :=
    (arrowCoeffLT_iff_sums_lt (arrowCanon_pairwise x) (arrowCanon_pairwise y)).mpr
      (by simpa only [arrowCanon_sum] using h)
  obtain ⟨d,hd,he⟩ := h'
  apply (arrowCoeffLT_iff_sums_lt (arrowRepeat_pairwise p (arrowCanon_pairwise x))
    (arrowRepeat_pairwise p (arrowCanon_pairwise y))).mp
  exact ⟨d,by simpa only [arrowRepeat_count] using Nat.mul_lt_mul_of_pos_left hd hp,
    fun q hq=>by simp only [arrowRepeat_count,he q hq]⟩

def arrowWithCoefficients (L : List Ordinal.{u}) (k : Ordinal.{u}→ℕ) : List Ordinal.{u} :=
  L.dedup.flatMap (fun d=>List.replicate (k d) d)

theorem arrowWithCoefficients_pairwise {L : List Ordinal.{u}} (hL : L.Pairwise (·≥·))
    (k : Ordinal.{u}→ℕ) :
    (arrowWithCoefficients L k).Pairwise (·≥·) := by
  refine List.pairwise_flatMap.mpr ⟨fun _ _=>List.pairwise_replicate.mpr (.inr le_rfl),?_⟩
  apply (List.Pairwise.sublist (List.dedup_sublist L) hL).imp
  intro a b h x hx y hy
  rw [(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2]
  exact h

theorem arrowWithCoefficients_count (L : List Ordinal.{u}) (k : Ordinal.{u}→ℕ)
    (hk : ∀ d,d∉L→k d=0) (d : Ordinal.{u}) :
    (arrowWithCoefficients L k).count d=k d := by
  have aux (E : List Ordinal.{u}) (hE : E.Nodup) :
      (E.flatMap (fun t=>List.replicate (k t) t)).count d=(if d∈E then k d else 0) := by
    induction E with
    | nil=>simp
    | cons e E ih =>
      rw [List.flatMap_cons,List.count_append,ih (List.nodup_cons.mp hE).2,List.count_replicate]
      by_cases he : e=d
      · subst e
        simp [(List.nodup_cons.mp hE).1]
      · simp [he,Ne.symm he]
  rw [arrowWithCoefficients,aux _ (List.nodup_dedup L)]
  by_cases h : d∈L
  · rw [ite_eq_left (List.mem_dedup.mpr h)]
  · rw [ite_eq_right (fun h₀=>h (List.mem_dedup.mp h₀)),hk d h]

def arrowNatCeil (n p : ℕ) : ℕ :=
  if n%p=0 then n/p else n/p+1

theorem arrowNatCeil_spec (n p : ℕ) (hp : 0<p) :
    n≤p*arrowNatCeil n p ∧ ∀ m<arrowNatCeil n p,p*m<n := by
  unfold arrowNatCeil
  have hN := Nat.div_add_mod n p
  have hR := Nat.mod_lt n hp
  by_cases h : n%p=0
  · rw [ite_eq_left h]
    refine ⟨by omega,fun m hm=>?_⟩
    have lt := Nat.mul_lt_mul_of_pos_left hm hp
    omega
  · rw [ite_eq_right h]
    refine ⟨by simp only [Nat.mul_add,Nat.mul_one]; omega,fun m hm=>?_⟩
    have le := Nat.mul_le_mul_left p (Nat.le_of_lt_succ hm)
    omega

theorem arrowNatCeil_eq_of_dvd {n p : ℕ} (hn : p∣n) :
    p*arrowNatCeil n p=n := by
  have h := Nat.dvd_iff_mod_eq_zero.mp hn
  rw [arrowNatCeil,ite_eq_left h]
  have H := Nat.div_add_mod n p
  omega

end
end InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.arrowNaturalMultiple_coeff
