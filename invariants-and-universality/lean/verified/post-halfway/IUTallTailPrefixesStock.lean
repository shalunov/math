import IUTallTailBitsStock

namespace InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity
open Set Filter Function Topology TopologicalSpace MeasureTheory
open Submeasure
open scoped Classical Topology
noncomputable section

variable {S : Set ℕ} {M : ExhaustionMass}

def tailPrefix (x : TailBits S) (n : ℕ) : Set (TailBits S) := {y | ∀ i : S,i.val<n→y i=x i}

theorem tailPrefix_self (x : TailBits S) (n : ℕ) : x∈tailPrefix x n := fun _ _=>rfl

theorem tailPrefix_isOpen (x : TailBits S) (n : ℕ) : IsOpen (tailPrefix x n) := by
  let D := {i : S | i.val<n}
  have cD : D.Finite :=
    (finite_Iio n).preimage Subtype.val_injective.injOn
  have he : tailPrefix x n=D.pi (fun i=>{x i}) := by
    ext y
    exact mem_pi.symm
  rw [he]
  exact isOpen_set_pi cD (fun _ _=>isOpen_discrete _)

theorem exists_tailPrefix_subset (x : TailBits S) {U : Set (TailBits S)}
    (oU : IsOpen U) (hx : x∈U) : ∃ n,tailPrefix x n⊆U := by
  have hU := oU.mem_nhds hx
  rw [nhds_pi,Filter.mem_pi] at hU
  obtain ⟨D,hD,V,hV,hU⟩ := hU
  obtain ⟨N,hN⟩ := (hD.image Subtype.val).bddAbove
  refine ⟨N+1,fun y hy=>hU (mem_pi.mpr (fun i hi=>?_))⟩
  have hi' : i.val<N+1 := Nat.lt_succ_of_le (hN ⟨i,hi,rfl⟩)
  rw [hy i hi']
  exact mem_of_mem_nhds (hV i)

def bitPatch (x y : TailBits S) (n : ℕ) : TailBits S :=
  fun i=>if i.val<n then y i else x i

theorem bitPatch_tendsto (x y : TailBits S) : Tendsto (bitPatch x y) atTop (𝓝 y) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply (tendsto_const_nhds (x:=y i)).congr'
  exact eventually_atTop.mpr ⟨i.val+1,fun n hn=>by
    simp only [bitPatch,ite_eq_left ((Nat.lt_succ_self _).trans_le hn)]⟩

theorem bitPatch_step (M : ExhaustionMass) (x y : TailBits S) (n : ℕ) :
    bitPatch x y (n+1)=bitPatch x y n ∨
      n∈S ∧ bitPatch x y (n+1)=singletonFlip M n • bitPatch x y n := by
  by_cases h : n∈S
  · by_cases hx : x ⟨n,h⟩=y ⟨n,h⟩
    · left
      funext i
      by_cases e : i.val=n
      · have iE : i=(⟨n,h⟩ : S) := Subtype.ext e
        subst i
        simpa [bitPatch] using hx.symm
      · have hi : (i.val<n+1) ↔ i.val<n := by omega
        simp only [bitPatch,hi]
    · right
      refine ⟨h,funext fun i=>?_⟩
      rw [singletonFlip_apply M S n]
      by_cases e : i.val=n
      · have iE : i=(⟨n,h⟩ : S) := Subtype.ext e
        subst i
        simp only [bitPatch,Nat.lt_succ_self,ite_eq_left,Nat.lt_irrefl,eq_self]
        revert hx
        cases x ⟨n,h⟩ <;> cases y ⟨n,h⟩ <;> simp
      · have hi : (i.val<n+1) ↔ i.val<n := by omega
        simp only [bitPatch,hi,ite_eq_right e]
  · left
    funext i
    have e : i.val≠n := fun h'=>h (h' ▸ i.property)
    have hi : (i.val<n+1) ↔ i.val<n := by omega
    simp only [bitPatch,hi]

def flipWord (M : ExhaustionMass) (L : List ℕ) : TailGroup M :=
  (L.map (singletonFlip M)).prod

theorem flipWord_append (M : ExhaustionMass) (L K : List ℕ) :
    flipWord M (L++K)=flipWord M L * flipWord M K := by simp [flipWord,List.prod_append]

theorem bitPatch_is_flipWord (M : ExhaustionMass) (x y : TailBits S) (n : ℕ) :
    ∃ L,bitPatch x y n=flipWord M L • x := by
  induction n with
  | zero =>
    exact ⟨[],by
      have h : bitPatch x y 0=x := funext fun _=>by simp [bitPatch]
      simpa [flipWord] using h⟩
  | succ n ih =>
    obtain ⟨L,hL⟩ := ih
    rcases bitPatch_step M x y n with h|⟨_,h⟩
    · exact ⟨L,h.trans hL⟩
    · refine ⟨n::L,?_⟩
      rw [h,hL]
      change singletonFlip M n • flipWord M L • x =
        (singletonFlip M n * flipWord M L) • x
      rw [mul_smul]

theorem bitPatch_mem_tailPrefix (x y : TailBits S) (n : ℕ) : bitPatch x y n∈tailPrefix y n :=
  fun _i hi=>ite_eq_left hi

theorem residual_flipWord_core (M : ExhaustionMass) {C : Set (TailBits S)} (rC : C∈residual _) :
    ∃ D : Set (TailBits S),D∈residual _ ∧ D⊆C ∧
      ∀ L x,x∈D→flipWord M L • x∈D := by
  let D : Set (TailBits S) := {x | ∀ L : List ℕ,flipWord M L • x∈C}
  have hD : D∈residual _ := by
    apply eventually_countable_forall.mpr
    intro L
    let e : TailBits S ≃ₜ TailBits S := Homeomorph.smul (flipWord M L)
    exact (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually rC
  refine ⟨D,hD,fun x hx=>?_,fun L x hx K=>?_⟩
  · have h := hx []
    change (1 : TailGroup M) • x∈C at h
    simpa only [one_smul] using h
  · rw [←mul_smul,←flipWord_append]
    exact hx (K++L)

end
end InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity

#print axioms InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity.bitPatch_is_flipWord
#print axioms InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity.residual_flipWord_core
