import IUGregoryActualPhysicalHCSubcarrier
import IUGregoryActualTransitiveHCHull
import IUGregoryRawOmegaRankBits
import Mathlib.Basic.Denumerable
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical

universe u
namespace InvariantsUniversality.GregoryFragment

theorem DeltaFormula.realize_iff_initial_membership_embedding
    {X : Type u} {E : ℕ→ℕ→Bool} (R : X→X→Prop) (f : ℕ↪X)
    (hR : ∀ a b,rawMem E a b ↔ R (f a) (f b))
    (down : ∀ b x,R x (f b)→x∈range f)
    {n : ℕ} (q : DeltaFormula n) (t : Fin n→ℕ) :
    q.realize (rawMem E) t ↔ q.realize R (f∘t) := by
  induction q with
  | equal i j => exact ⟨congrArg f,fun e=>f.injective e⟩
  | mem i j => exact hR (t i) (t j)
  | neg q ih => exact not_congr (ih t)
  | and p q ihp ihq => exact and_congr (ihp t) (ihq t)
  | boundedExists b q ih =>
    have e (x : ℕ) : f∘Fin.snoc t x=Fin.snoc (f∘t) (f x) := by
      funext i
      refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [Function.comp_apply]
    constructor
    · rintro ⟨x,hx,hq⟩
      exact ⟨f x,(hR x (t b)).mp hx,e x ▸ (ih _).mp hq⟩
    · rintro ⟨x,hx,hq⟩
      obtain ⟨a,rfl⟩ := down (t b) x hx
      exact ⟨a,(hR a (t b)).mpr hx,(ih _).mpr ((e a).symm ▸ hq)⟩

structure CountableActualHCPresentation (H : Set ActualHC) where
  closed : ClosedActualHCHull H
  address : ℕ≃H

namespace CountableActualHCPresentation

variable {H : Set ActualHC} (N : CountableActualHCPresentation H)

def value : ℕ↪ActualHC :=
  ⟨fun n=>(N.address n).val,fun _ _ e=>N.address.injective (Subtype.ext e)⟩

noncomputable def memBits (a b : ℕ) : Bool := decide (hcMem (N.value a) (N.value b))

def numAddress (n : ℕ) : ℕ := N.address.symm ⟨HCUniverse.numeral n,N.closed.numeral_closed n⟩

noncomputable def omegaAddress : ℕ := N.address.symm ⟨HCUniverse.omega,N.closed.omega⟩

theorem numeral_read (n : ℕ) : N.value (N.numAddress n)=HCUniverse.numeral n :=
  congrArg Subtype.val (N.address.apply_symm_apply _)

theorem omega_read : N.value N.omegaAddress=HCUniverse.omega :=
  congrArg Subtype.val (N.address.apply_symm_apply _)

theorem raw_mem (a b : ℕ) : rawMem N.memBits a b ↔ hcMem (N.value a) (N.value b) := by
  simp [rawMem,memBits]

theorem covers {b : ActualHC} (h : b∈H) : ∃ i,N.value i=b :=
  ⟨N.address.symm ⟨b,h⟩,congrArg Subtype.val (N.address.apply_symm_apply _)⟩

theorem down (a : ℕ) (b : ActualHC) (hb : hcMem b (N.value a)) : b∈range N.value :=
  N.covers (N.closed.down _ (N.address a).property _ hb)

theorem extensional (a b : ℕ) (e : ∀ i,rawMem N.memBits i a↔rawMem N.memBits i b) : a=b :=
  rawHC_subcarrier_extensional N.value N.down a b
    (fun i=>(N.raw_mem i a).symm.trans ((e i).trans (N.raw_mem i b)))

theorem well_founded : WellFounded (rawMem N.memBits) := by
  have lift : WellFounded (fun a b=>hcMem (N.value a) (N.value b)) :=
    InvImage.wf N.value HCUniverse.membership_wellFounded
  exact Subrelation.wf (fun {a b} h=>(N.raw_mem a b).mp h) lift

theorem standard : OmegaStandard N.memBits N.numAddress N.omegaAddress := by
  refine ⟨?_,?_,?_⟩
  · intro a
    have n : ¬ rawMem N.memBits a (N.numAddress 0) := by
      intro h
      have e := (N.raw_mem _ _).mp h
      rw [N.numeral_read] at e
      obtain ⟨j,hj,_⟩ := (HCUniverse.mem_natCode_iff 0).mp e
      omega
    have h : N.memBits a (N.numAddress 0)≠true := n
    cases e : N.memBits a (N.numAddress 0)
    · rfl
    · exact (h e).elim
  · intro n a
    change rawMem N.memBits a (N.numAddress (n+1)) ↔ rawMem N.memBits a (N.numAddress n) ∨ a=N.numAddress n
    rw [N.raw_mem,N.raw_mem,N.numeral_read,N.numeral_read]
    change (N.value a).val∈HCUniverse.natCode (n+1) ↔
      (N.value a).val∈HCUniverse.natCode n ∨ a=N.numAddress n
    rw [HCUniverse.natCode,ZFSet.mem_insert_iff,or_comm]
    exact or_congr Iff.rfl
      ⟨fun h=>N.value.injective (Subtype.ext (h.trans (congrArg Subtype.val (N.numeral_read n)).symm)),
        fun h=>h.symm ▸ congrArg Subtype.val (N.numeral_read n)⟩
  · intro a
    change rawMem N.memBits a N.omegaAddress ↔ _
    rw [N.raw_mem,N.omega_read]
    exact (HCUniverse.mem_omega_iff _).trans (exists_congr (fun n=>
      ⟨fun h=>N.value.injective (Subtype.ext (h.trans (congrArg Subtype.val (N.numeral_read n)).symm)),
        fun h=>h.symm ▸ congrArg Subtype.val (N.numeral_read n)⟩))

theorem exists_of_hull (C : ClosedActualHCHull H) : Nonempty (CountableActualHCPresentation H) := by
  let : Countable H := C.countable.to_subtype
  let g (n : ℕ) : H := ⟨HCUniverse.numeral n,C.numeral_closed n⟩
  let : Infinite H := Infinite.of_injective g
    (fun _ _ h=>HCUniverse.natCode_injective (congrArg (fun z : H=>z.val.val) h))
  obtain ⟨e⟩ : Nonempty (ℕ≃H) := nonempty_equiv_of_countable
  exact ⟨⟨C,e⟩⟩

theorem readDelta {n : ℕ} (q : DeltaFormula n) (t : Fin n→ℕ) :
    q.realize (rawMem N.memBits) t ↔ q.realize hcMem (N.value∘t) :=
  DeltaFormula.realize_iff_initial_membership_embedding hcMem N.value N.raw_mem N.down q t

noncomputable def physical : PhysicalHCReading (A:=ℕ) N.memBits :=
  PhysicalHCReading.ofRawSubcarrier N.value N.down

end CountableActualHCPresentation
end InvariantsUniversality.GregoryFragment
