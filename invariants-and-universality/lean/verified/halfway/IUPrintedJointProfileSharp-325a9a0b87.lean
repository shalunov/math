import IUPrintedJointProfile
import IUPrintedLimitStrips
import Mathlib.SetTheory.Cardinal.Arithmetic

open Set Function Ordinal Order Cardinal
open scoped Classical Cardinal
namespace InvariantsUniversality.Chapter1
noncomputable section
universe u

theorem printed_exists_rule_cap_iff_sup
    (allowed : Ordinal.{u}→Prop)
    (down : ∀ {s t},s≤t→allowed t→allowed s) (l : ℕ→Ordinal.{u}) :
    (∃ e,allowed e ∧ ∀ n,l n≤e) ↔ allowed (sSup (Set.range l)) := by
  have bounded : BddAbove (Set.range l) := Ordinal.bddAbove_of_small
  constructor
  · rintro ⟨e,he,h⟩
    exact down (csSup_le' (by rintro _ ⟨n,rfl⟩; exact h n)) he
  · intro h
    exact ⟨_,h,fun n=>le_csSup bounded (mem_range_self n)⟩

theorem printed_omega_tail_eq_of_lt {x : Ordinal.{u}} (h : x<ω) : tail (ω : Ordinal.{u}) x=ω := by
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 h
  exact Ordinal.sub_eq_of_add_eq (Ordinal.natCast_add_omega0 n)

def PrintedStrictStripBank (F : Set (ℕ→ℕ)) : Set (Set (ℕ×ℕ)) :=
  {A | (∃ p,A={p}) ∨ ∃ f∈F,A=printedStrip f}

def printedStrictStripS {F : Set (ℕ→ℕ)} (_ : PrintedStrictStripBank F) : Set (ℕ×ℕ) := ∅

def printedStrictStripT {F : Set (ℕ→ℕ)} (x : PrintedStrictStripBank F) : Set (ℕ×ℕ) := x.val

def printedStrictStripAllowed {F : Set (ℕ→ℕ)} (_ : PrintedStrictStripBank F)
    (d : Ordinal.{u}) : Prop := d<ω

def printedSingletonForbidden (m : ℕ) : Set (ℕ×ℕ) := (printedRow m)ᶜ

theorem printedStrictStrip_card {F : Set (ℕ→ℕ)} (h : Cardinal.mk ↑F=printedBoundingNumber) :
    Cardinal.mk ↑(noMaxTargets (printedStrictStripT (F:=F)) printedStrictStripAllowed.{u})=printedBoundingNumber := by
  let V := PrintedStrictStripBank F
  have eq : noMaxTargets (printedStrictStripT (F:=F)) (printedStrictStripAllowed.{u})=V := by
    ext A
    constructor
    · rintro ⟨k,_,e⟩
      exact e ▸ k.property
    · intro hA
      refine ⟨⟨A,hA⟩,?_,rfl⟩
      rintro ⟨d,hd,hmax⟩
      have dlt : d<ω := hd
      obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 dlt
      have allow : printedStrictStripAllowed (⟨A,hA⟩ : V) ((n+1 : ℕ) : Ordinal.{u}) :=
        Ordinal.lt_omega0.2 ⟨n+1,rfl⟩
      have h := hmax _ allow
      exact Nat.not_succ_le_self _ (Nat.cast_le.1 h)
  rw [eq]
  let ip (f : F) : V := ⟨printedStrip f.val,Or.inr ⟨f.val,f.property,rfl⟩⟩
  have inj : Injective ip := by
    intro x y eq
    exact Subtype.ext (printedStrip_injective (congrArg (fun z : V=>z.val) eq))
  have lower := Cardinal.mk_le_of_injective inj
  rw [h] at lower
  let onto : (ℕ×ℕ) ⊕ F→V :=
    fun s=>match s with
      | Sum.inl p => ⟨{p},Or.inl ⟨p,rfl⟩⟩
      | Sum.inr f => ip f
  have sur : Surjective onto := by
    rintro ⟨x,hx⟩
    rcases hx with ⟨p,rfl⟩|⟨f,hf,rfl⟩
    · exact ⟨Sum.inl p,rfl⟩
    · exact ⟨Sum.inr ⟨f,hf⟩,rfl⟩
  have le := Cardinal.mk_le_of_surjective sur
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,h] at le
  have small : Cardinal.mk (ℕ×ℕ)≤printedBoundingNumber :=
    Cardinal.mk_le_aleph0.trans printedBoundingNumber_aleph0_lt.le
  exact (le.trans_eq (Cardinal.add_eq_right printedBoundingNumber_aleph0_lt.le small)).antisymm lower

theorem printedStrictStrip_meets_each_row_finite {F : Set (ℕ→ℕ)}
    {A : Set (ℕ×ℕ)} (hA : A∈PrintedStrictStripBank F) (m : ℕ) :
    (A∩printedRow m).Finite := by
  rcases hA with ⟨p,rfl⟩|⟨f,_,rfl⟩
  · exact (Set.finite_singleton p).subset (fun _ h=>h.1)
  · apply Set.Finite.of_injOn (f:=Prod.snd) (t:={k : ℕ | k≤f m}) _ _ (Set.finite_le_nat (f m))
    · intro p hp
      change p.2≤f m
      have r : p.1=m := hp.2
      exact r ▸ hp.1
    · intro p hp q hq e
      have a : p.1=m := hp.2
      have b : q.1=m := hq.2
      exact Prod.ext (a.trans b.symm) e

theorem printedStrip_row_cut_below_of_finite_support {v : ℕ×ℕ→Ordinal.{u}}
    (hv : ∀ p,v p≤ω) (m : ℕ) (zero : ∀ p,p.1≠m→v p=0)
    (lt : ∀ p∈printedRow m,v p<ω) (U : Set (ℕ×ℕ)) (f : (U∩printedRow m).Finite) :
    cut v U<ω := by
  have eq : cut v U=cut v (U∩printedRow m) := by
    apply le_antisymm
    · apply (cut_le_iff hv U).2
      intro p hp
      by_cases e : p.1=m
      · exact le_cut hv ⟨hp,e⟩
      · rw [zero p e]
        exact zero_le
    · exact (cut_le_iff hv _).2 fun p hp=>le_cut hv hp.1
  rw [eq]
  by_cases ne : (U∩printedRow m).Nonempty
  · let _ : Nonempty ↑(U∩printedRow m) := ne.to_subtype
    let _ : Finite ↑(U∩printedRow m) := f.to_subtype
    obtain ⟨max,hm⟩ := Finite.exists_max (fun p : ↥(U∩printedRow m)=>v p.val)
    exact ((cut_le_iff hv _).2 (fun p hp=>hm ⟨p,hp⟩)).trans_lt (lt _ max.property.2)
  · have empty : U∩printedRow m=∅ := Set.not_nonempty_iff_eq_empty.1 ne
    rw [empty,cut_empty]
    exact Ordinal.omega0_pos

/-- Sharp counterexample for the Chapter 4 numeric theorem: actual
singleton supports, all heights omega, exact b distinct no-max sets,
all scalar optima attained, every endpoint quota allowed, and no
jointly admissible optimizer. -/
theorem printed_joint_profile_bounding_sharp :
    ∃ F : Set (ℕ→ℕ),
    let a (_ : ℕ) : Ordinal.{u} := ω
    let S := printedStrictStripS (F:=F)
    let T := printedStrictStripT (F:=F)
    let A := printedStrictStripAllowed.{u} (F:=F)
    let Z := printedSingletonForbidden
    ∃ B : ∀ n,BlockTape (a n),∃ hB : ∀ n,(B n).cantor,
    let q := printedScalarEndpointProfile a B hB S T A Z (fun _=>Ordinal.omega0_pos)
    let D := printedScalarMinimum a S T A Z
    Cardinal.mk ↑(noMaxTargets T A)=printedBoundingNumber ∧
    (∀ n,∃ v,PrintedColumnAdmissible a S T A Z n v ∧ ∀ U,tail (a n) (cut v U)=D n U) ∧
    (∀ k,A k (sSup (Set.range (fun n=>tail (q n (T k)) (q n (S k)))))) ∧
    ¬∃ j,PrintedArrayAdmissible a S T A Z j ∧ ∀ n U,tail (a n) (cut (j n) U)=D n U := by
  obtain ⟨F,hF,un,monoF⟩ := printedBoundingNumber_monotone_witness
  let a (_ : ℕ) : Ordinal.{u} := ω
  let S := printedStrictStripS (F:=F)
  let T := printedStrictStripT (F:=F)
  let A := printedStrictStripAllowed.{u} (F:=F)
  let Z := printedSingletonForbidden
  obtain ⟨B,hB⟩ := existsCantorBlockTape (ω : Ordinal.{u})
  let D := printedScalarMinimum a S T A Z
  let q := printedScalarEndpointProfile a (fun _=>B) (fun _=>hB) S T A Z (fun _=>Ordinal.omega0_pos)
  let r (n : ℕ) : Ordinal.{u} := n
  have hr (n : ℕ) : r n<ω := Ordinal.lt_omega0.2 ⟨n,rfl⟩
  have rmono : Monotone r := fun _ _ h=>Nat.cast_le.2 h
  have cof (b : Ordinal.{u}) (hb : b<ω) : ∃ n,b<r n := by
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 hb
    exact ⟨n+1,Nat.cast_lt.2 (Nat.lt_succ_self n)⟩
  let row (m : ℕ) := printedRowVector r m
  have hrow (m : ℕ) : PrintedColumnAdmissible a S T A Z m (row m) := by
    refine ⟨⟨fun p=>(printedRowVector_lt Ordinal.omega0_pos r hr m p).le,?_⟩,?_⟩
    · intro k
      change tail (cut (row m) k.val) (cut (row m) ∅)<ω
      rw [cut_empty,tail,Ordinal.sub_zero]
      exact printedRowVector_cut_finite Ordinal.omega0_pos r hr m _ (printedStrictStrip_meets_each_row_finite k.property m)
    · intro p hp
      have ne : p.1≠m := hp
      simp [row,printedRowVector,ne]
  have lt {m : ℕ} {v : ℕ×ℕ→Ordinal.{u}} (hv : PrintedColumnAdmissible a S T A Z m v)
      (p : ℕ×ℕ) : v p<ω := by
    let k : PrintedStrictStripBank F := ⟨{p},Or.inl ⟨p,rfl⟩⟩
    have rule := hv.1.2 k
    change tail (cut v {p}) (cut v ∅)<ω at rule
    rw [cut_empty,tail,Ordinal.sub_zero] at rule
    exact (le_cut hv.1.1 (mem_singleton p)).trans_lt rule
  have rowOpt (m : ℕ) (U : Set (ℕ×ℕ)) : tail (a m) (cut (row m) U)=D m U := by
    have le : D m U≤tail (a m) (cut (row m) U) := minResidual_le (hrow m) (a m) U
    by_cases finite : (U∩printedRow m).Finite
    · obtain ⟨w,hw,eq⟩ := minResidual_attained ⟨row m,hrow m⟩ (a m) U
      have fo (p : ℕ×ℕ) (h : p.1≠m) : w p=0 := hw.2 p h
      have sub := printedStrip_row_cut_below_of_finite_support hw.1.1 m fo (fun p _=>lt hw p) U finite
      have ours := printedRowVector_cut_finite Ordinal.omega0_pos r hr m U finite
      exact (printed_omega_tail_eq_of_lt ours).trans ((printed_omega_tail_eq_of_lt sub).symm.trans eq)
    · have eq := printedRowVector_cut_infinite Ordinal.omega0_pos r hr rmono cof m U finite
      apply le_antisymm _ le
      change tail (ω : Ordinal.{u}) (cut (row m) U)≤_
      rw [eq,tail,Ordinal.sub_self]
      exact zero_le
  have q0 (n : ℕ) (k : PrintedStrictStripBank F) : q n (T k)=0 := by
    obtain ⟨j,hj,he⟩ := (printedScalarEndpointProfile_exists a (fun _=>B) (fun _=>hB)
      S T A Z (fun _=>Ordinal.omega0_pos) n (T k)).choose_spec.1
    have hlt := hj.1.2 k
    change tail (cut j (T k)) (cut j ∅)<ω at hlt
    rw [cut_empty,tail,Ordinal.sub_zero] at hlt
    have le := B.compare_round_of_tail hB (cut_le_height hj.1.1 _) (zero_le : (0 : Ordinal.{u})≤ω) (by
      rw [printed_omega_tail_eq_of_lt hlt,tail,Ordinal.sub_zero])
    rw [B.round_eq_of_endpoint B.zeroEndpoint] at le
    exact he.trans (le.antisymm zero_le)
  refine ⟨F,(fun _=>B),(fun _=>hB),printedStrictStrip_card hF,
    fun n=>⟨row n,hrow n,rowOpt n⟩,?_,?_⟩
  · intro k
    exact (printed_exists_rule_cap_iff_sup (A k) (fun le h=>le.trans_lt h) _).1
      ⟨0,Ordinal.omega0_pos,fun n=>by
        change tail (q n (T k)) (q n (S k))≤0
        rw [q0 n k,tail,Ordinal.zero_sub]⟩
  · rintro ⟨j,hj,opt⟩
    let v (p : ℕ×ℕ) := j p.1 p
    have vlt (p : ℕ×ℕ) : v p<ω := lt (hj.1 p.1) _
    have strips (f : ℕ→ℕ) (hf : f∈F) : cut v (printedStrip f)<ω := by
      let k : PrintedStrictStripBank F := ⟨printedStrip f,Or.inr ⟨f,hf,rfl⟩⟩
      obtain ⟨b,hb,hs⟩ := hj.2 k
      have cb (p : ℕ×ℕ) (hp : p∈printedStrip f) : v p≤b := by
        have t := hs p.1
        change tail (cut (j p.1) (printedStrip f)) (cut (j p.1) ∅)≤b at t
        rw [cut_empty,tail,Ordinal.sub_zero] at t
        exact (le_cut (hj.1 p.1).1.1 hp).trans t
      exact ((cut_le_iff (fun p=>(vlt p).le) _).2 cb).trans_lt hb
    have off := printedStrip_uniform_off_finite_rows r hr rmono cof F un monoF v vlt strips
    have reached := printedStrip_finitely_many_reached_rows v vlt off
    apply Set.infinite_univ (reached.subset ?_)
    intro m _
    have inf : (printedRow m).Infinite := by
      have eq : printedRow m=Set.range (fun k : ℕ=>(m,k)) := by
        ext p
        rcases p with ⟨j,k⟩
        exact ⟨fun e=>⟨k,Prod.ext e.symm rfl⟩,fun ⟨l,e⟩=>(congrArg Prod.fst e).symm⟩
      rw [eq]
      exact Set.infinite_range_of_injective (fun _ _ e=>congrArg Prod.snd e)
    have cofinal := printedRowVector_cut_infinite Ordinal.omega0_pos r hr rmono cof m (printedRow m)
      (by rwa [inter_self])
    have mn := rowOpt m (printedRow m)
    change tail (ω : Ordinal.{u}) (cut (row m) (printedRow m))=D m (printedRow m) at mn
    have dom := opt m (printedRow m)
    rw [cofinal,tail,Ordinal.sub_self] at mn
    change cut v (printedRow m)=ω
    have eq : cut v (printedRow m)=cut (j m) (printedRow m) := cut_congr_on (fun p hp=>by
      have e : p.1=m := hp
      exact congrArg (fun n=>j n p) e)
    rw [eq]
    refine (cut_le_height (hj.1 m).1.1 _).antisymm (le_of_not_gt fun h=>?_ )
    exact Ordinal.omega0_ne_zero (((printed_omega_tail_eq_of_lt h).symm.trans dom).trans mn.symm)

#print axioms printed_exists_rule_cap_iff_sup
#print axioms printed_joint_profile_bounding_sharp
end
end InvariantsUniversality.Chapter1
