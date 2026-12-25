import IUGregoryActualPosetROCore
import IUGregoryActualIndependentBooleanProductCore
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Tactic.Push

open Set Order
open scoped Classical

namespace InvariantsUniversality.GregoryCollapse

open EastonGround
universe u v w
variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

private theorem regularize_fst (U : P→Prop) (p : P) (q : Q) :
    regularize (fun xy : P×Q=>U xy.1) (p,q) ↔ regularize U p := by
  constructor
  · intro h a ha
    obtain ⟨⟨b,c⟩,hb,hu⟩ := h (a,q) ⟨ha,le_rfl⟩
    exact ⟨b,hb.1,hu⟩
  · rintro h ⟨a,b⟩ hab
    obtain ⟨c,hc,hu⟩ := h a hab.1
    exact ⟨(c,b),⟨hc,le_rfl⟩,hu⟩

private theorem regularize_snd (U : Q→Prop) (p : P) (q : Q) :
    regularize (fun xy : P×Q=>U xy.2) (p,q) ↔ regularize U q := by
  constructor
  · intro h a ha
    obtain ⟨⟨b,c⟩,hb,hu⟩ := h (p,a) ⟨le_rfl,ha⟩
    exact ⟨c,hb.2,hu⟩
  · rintro h ⟨a,b⟩ hab
    obtain ⟨c,hc,hu⟩ := h b hab.2
    exact ⟨(a,c),⟨le_rfl,hc⟩,hu⟩

def roFst (B : PosetRO P) : PosetRO (P×Q) := by
  let U : LowerSet (P×Q) :=
    ⟨{x | x.1∈roSet B},fun _ _ hl hm=>(B : LowerSet P).lower hl.1 hm⟩
  refine ⟨U,?_⟩
  change (Uᶜᶜ : LowerSet (P×Q))=U
  ext ⟨p,q⟩
  exact (lower_mem_double U (p,q)).trans
    ((regularize_fst (fun p=>p∈roSet B) p q).trans (regularize_roSet B p))

def roSnd (B : PosetRO Q) : PosetRO (P×Q) := by
  let U : LowerSet (P×Q) :=
    ⟨{x | x.2∈roSet B},fun _ _ hl hm=>(B : LowerSet Q).lower hl.2 hm⟩
  refine ⟨U,?_⟩
  change (Uᶜᶜ : LowerSet (P×Q))=U
  ext ⟨p,q⟩
  exact (lower_mem_double U (p,q)).trans
    ((regularize_snd (fun q=>q∈roSet B) p q).trans (regularize_roSet B q))

theorem roFst_read (B : PosetRO P) (p : P) (q : Q) :
    (p,q)∈roSet (roFst B) ↔ p∈roSet B := Iff.rfl

theorem roSnd_read (B : PosetRO Q) (p : P) (q : Q) :
    (p,q)∈roSet (roSnd B) ↔ q∈roSet B := Iff.rfl

theorem roSet_iInf_arb {I : Type w} (B : I→PosetRO P) (p : P) :
    p∈roSet (⨅ i,B i) ↔ ∀ i,p∈roSet (B i) := by
  simp only [←condition_le_iff,le_iInf_iff]

def fstComplete : CompleteLatticeHom (PosetRO P) (PosetRO (P×Q)) where
  toFun := roFst
  map_sSup' S := by
    apply Heyting.Regular.coe_injective
    ext ⟨p,q⟩
    change (p,q)∈roSet (roFst (sSup S)) ↔ (p,q)∈roSet (sSup (roFst '' S))
    rw [roFst_read,sSup_eq_iSup' S,sSup_image',roSet_iSup_any,roSet_iSup_any]
    exact (regularize_fst (fun p=>∃ B : S,p∈roSet (B : PosetRO P)) p q).symm
  map_sInf' S := by
    apply Heyting.Regular.coe_injective
    ext ⟨p,q⟩
    change (p,q)∈roSet (roFst (sInf S)) ↔ (p,q)∈roSet (sInf (roFst '' S))
    rw [roFst_read,sInf_eq_iInf' S,sInf_image',roSet_iInf_arb,roSet_iInf_arb]
    exact Iff.rfl

def sndComplete : CompleteLatticeHom (PosetRO Q) (PosetRO (P×Q)) where
  toFun := roSnd
  map_sSup' S := by
    apply Heyting.Regular.coe_injective
    ext ⟨p,q⟩
    change (p,q)∈roSet (roSnd (sSup S)) ↔ (p,q)∈roSet (sSup (roSnd '' S))
    rw [roSnd_read,sSup_eq_iSup' S,sSup_image',roSet_iSup_any,roSet_iSup_any]
    exact (regularize_snd (fun q=>∃ B : S,q∈roSet (B : PosetRO Q)) p q).symm
  map_sInf' S := by
    apply Heyting.Regular.coe_injective
    ext ⟨p,q⟩
    change (p,q)∈roSet (roSnd (sInf S)) ↔ (p,q)∈roSet (sInf (roSnd '' S))
    rw [roSnd_read,sInf_eq_iInf' S,sInf_image',roSet_iInf_arb,roSet_iInf_arb]
    exact Iff.rfl

theorem witness_nonzero (B : PosetRO P) (h : B≠⊥) : ∃ p,p∈roSet B := by
  by_contra! hn
  apply h
  apply Heyting.Regular.coe_injective
  ext p
  exact ⟨fun h'=>(hn p h').elim,fun h'=>h'.elim⟩

theorem rectangle_nonzero {B : PosetRO P} {C : PosetRO Q} (hb : B≠⊥) (hc : C≠⊥) :
    roFst B⊓roSnd C≠(⊥ : PosetRO (P×Q)) := by
  obtain ⟨p,hp⟩ := witness_nonzero B hb
  obtain ⟨q,hq⟩ := witness_nonzero C hc
  have h : (p,q)∈roSet (roFst B⊓roSnd C) :=
    (roSet_inf _ _ _).mpr ⟨(roFst_read B p q).mpr hp,(roSnd_read C p q).mpr hq⟩
  intro e
  exact roSet_bot _ (e ▸ h)

theorem condition_nonzero_explicit (p : P) : condition p≠⊥ := by
  intro h
  have r := (condition_le_iff p (condition p)).mp le_rfl
  exact roSet_bot p (h ▸ r)

theorem condition_read_dense (p a : P) :
    a∈roSet (condition p) ↔ ∀ r≤a,∃ s≤r,s≤p := lower_mem_double _ _

theorem actual_dense_rectangles (D : PosetRO (P×Q)) (hD : D≠⊥) :
    ∃ B : PosetRO P,∃ C : PosetRO Q,B≠⊥ ∧ C≠⊥ ∧ roFst B⊓roSnd C≤D := by
  obtain ⟨⟨p,q⟩,hpq⟩ := witness_nonzero D hD
  refine ⟨condition p,condition q,condition_nonzero_explicit p,condition_nonzero_explicit q,?_⟩
  change ∀ s,s∈roSet (roFst (condition p)⊓roSnd (condition q))→s∈roSet D
  rintro ⟨x,y⟩ h
  obtain ⟨ha,hb⟩ := (roSet_inf _ _ _).mp h
  apply (regularize_roSet D _).mp
  rintro ⟨x',y'⟩ hxy
  obtain ⟨x'', hx₁,hx₂⟩ :=
    (condition_read_dense p x).mp ((roFst_read _ x y).mp ha) x' hxy.1
  obtain ⟨y'', hy₁,hy₂⟩ :=
    (condition_read_dense q y).mp ((roSnd_read _ x y).mp hb) y' hxy.2
  exact ⟨(x'',y''),⟨hx₁,hy₁⟩,(D : LowerSet (P×Q)).lower ⟨hx₂,hy₂⟩ hpq⟩

/-- Actual independent product completion by the literal product
of posets, not the direct product of the factor Boolean algebras. -/
def actualPosetROIndependentProduct (P : Type u) (Q : Type v) [Preorder P] [Preorder Q] :
    InvariantsUniversality.HomogeneousHost.IndependentBooleanProduct
      (PosetRO P) (PosetRO Q) (PosetRO (P×Q)) where
  left := fstComplete
  right := sndComplete
  nonzero := rectangle_nonzero
  rectangle := actual_dense_rectangles

#print axioms actualPosetROIndependentProduct
#print axioms fstComplete
#print axioms sndComplete
#print axioms rectangle_nonzero
#print axioms actual_dense_rectangles

end InvariantsUniversality.GregoryCollapse
