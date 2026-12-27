import IU631Subset
import IU631Scope
open IU16410 IU823FO
open IU823 (U TransitiveZF RealM om)
open IU1082 (nat real)
open IU631 (C Q K X Tag QuotM q)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631FO
universe u
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}

/-- A change of presentation of the membership relation. No identification
with a transitive set is available for a general membership model. -/
structure Iso (M : Model.{u}) {L : U} (Z : TransitiveZF L) where
  e : M.obj ≃ {x : U // x ∈ L}
  mem : ∀ a b, M.mem a b ↔ (e a).val ∈ (e b).val

namespace Iso
variable (I : Iso M Z)
def out (t : M.obj) := (I.e t).val
def inn {x : U} (h : x ∈ L) := I.e.symm ⟨x,h⟩

theorem inj : Function.Injective I.out :=
  Subtype.val_injective.comp I.e.injective

theorem back {x : U} (h : x ∈ L) : I.out (I.inn h) = x := by
  simp only [out,inn,Equiv.apply_symm_apply]

theorem elem (a b : M.obj) : M.mem a b ↔ I.out a ∈ I.out b := I.mem a b
theorem inside (a : M.obj) : I.out a ∈ L := (I.e a).property

theorem onto {a : M.obj} {x : U} (h : x ∈ I.out a) :
    ∃ t, I.out t = x ∧ M.mem t a := by
  have m := Z.transitive h (I.inside a)
  exact ⟨I.inn m,I.back m,(I.elem _ _).mpr (by rwa [I.back])⟩

theorem outExt {a : M.obj} {x : U} (h : ∀ t, M.mem t a ↔ I.out t ∈ x)
    (s : ∀ t ∈ x, t ∈ L) : I.out a = x := by
  ext t
  constructor
  · intro u
    obtain ⟨v,rfl,g⟩ := I.onto u
    exact (h v).mp g
  · intro u
    have l := s t u
    rw [← I.back l,← I.elem,h,I.back]
    exact u

theorem ordered (x y : M.obj) : I.out (M.ordered x y) = ZFSet.pair (I.out x) (I.out y) := by
  have p (a b : M.obj) : I.out (M.pair a b) = {I.out a,I.out b} := by
    apply I.outExt
    · intro t
      simp only [M.pair_spec,ZFSet.mem_pair,I.inj.eq_iff]
    · intro t h
      rcases ZFSet.mem_pair.mp h with rfl|rfl <;> exact I.inside _
  unfold Sets.ordered Sets.singleton ZFSet.pair
  rw [p,p,p]
  simp

def liftN : ℕ → N M
  | 0 => 0
  | n+1 => S (liftN n)

theorem lift (n : ℕ) : I.out (liftN (M:=M) n).v = nat n := by
  induction n with
  | zero =>
    apply I.outExt
    · intro t
      exact iff_of_false (M.empty_spec _) (by simp [nat])
    · simp [nat]
  | succ n ih =>
    rw [show nat (n+1) = insert (nat n) (nat n) by simp [nat,Ordinal.toZFSet_add_one]]
    apply I.outExt
    · intro t
      rw [ZFSet.mem_insert_iff,← ih,I.inj.eq_iff,← I.elem]
      change M.mem t (M.sUnion (M.pair _ (M.pair _ _))) ↔ _
      rw [M.union_spec]
      simp only [M.pair_spec]
      constructor
      · rintro ⟨x,rfl|rfl,h⟩
        · exact .inr h
        · exact .inl (((M.pair_spec _ _ _).mp h).elim id id)
      · rintro (k|k)
        · exact ⟨_,.inr rfl,(M.pair_spec _ _ _).mpr (.inl k)⟩
        · exact ⟨_,.inl rfl,k⟩
    · intro t h
      rcases ZFSet.mem_insert_iff.mp h with rfl|k
      · exact Z.natural _
      · exact Z.transitive k (Z.natural _)

theorem omega : I.out M.omega = om := by
  have mem (t) : M.mem t (I.inn Z.omega) ↔ ∃ n, nat n = I.out t := by
    rw [I.elem,I.back,ZFSet.mem_range]
  have sub : M.sub M.omega (I.inn Z.omega) := by
    apply M.infinity.2
    refine ⟨(mem _).mpr ⟨0,(I.lift 0).symm⟩,?_⟩
    intro a ha
    obtain ⟨n,e⟩ := (mem _).mp ha
    have r := I.inj ((I.lift n).trans e)
    subst a
    exact (mem _).mpr ⟨n+1,(I.lift (n+1)).symm⟩
  apply I.outExt
  · intro t
    rw [om,ZFSet.mem_range]
    exact ⟨fun h => (mem _).mp (sub _ h),by
      rintro ⟨n,h⟩
      rw [← I.inj ((I.lift n).trans h)]
      exact (liftN n).ok⟩
  · exact fun _ h => Z.transitive h Z.omega

include I
theorem standard (i : N M) : ∃ n, liftN n = i := by
  have h := (I.elem _ _).mp i.ok
  rw [I.omega,om,ZFSet.mem_range] at h
  obtain ⟨n,e⟩ := h
  exact ⟨n,N.ext (I.inj ((I.lift n).trans e))⟩

theorem liftLE (n m : ℕ) : liftN (M:=M) n ≤ liftN m ↔ n ≤ m := by
  have l : liftN (M:=M) n < liftN m ↔ n < m := by
    rw [← IU823.nat_mem,← I.lift,← I.lift,← I.elem]
    rfl
  have e : liftN (M:=M) n = liftN m ↔ n = m :=
    ⟨fun h => IU1082.nat_injective (by rw [← I.lift,← I.lift,h]),congrArg liftN⟩
  exact (or_congr e l).trans (by omega)

end Iso
end IU631FO
