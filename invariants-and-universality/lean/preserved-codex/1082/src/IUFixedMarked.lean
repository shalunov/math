import IUFixedValuation
import IUFixedPool

/-!
# Marked values of a ground table

Separate the triples indexed by a natural and a condition. One functional
Replacement then constructs the name of the graph with the value first
and the ground natural second. The diagonal bit is tested only after
valuation using bounded Separation in the extension.
-/

set_option autoImplicit false
noncomputable section

namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet NameSchema

namespace Marked

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both

def triples : Formula :=
  (A fun w => A fun C => A fun U => separate U fun x =>
    Eb w fun i => Eb C fun p => E fun v => x ≐ₘ pack (pack i p) v) 0

def entries : Formula :=
  (A fun w => A fun C => A fun H => replaceBy fun x e =>
    Eb w fun i => Eb C fun p => E fun v => E fun j => E fun z =>
      x ≐ₘ pack (pack i p) v ∧ₘ pack i j ∊ₘ H ∧ₘ ordTest C v j z ∧ₘ e ≐ₘ pack z p) 0

private def markF (w t c D e : Tm) : Fm :=
  Eb w fun i => Eb w fun k => Eb D fun y =>
    e ≐ₘ pack y i ∧ₘ pack (pack i i) k ∊ₘ t ∧ₘ k ∊ₘ c

end Marked

open Marked

def markedSentences : List Formula := [triples, entries]

theorem markedClosed (s : Formula) (hs : s ∈ markedSentences) : s.Scoped 0 := by
  simp only [markedSentences, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide

namespace Marked

private def Typed (M C x : ZFSet.{0}) : Prop :=
  ∃ i ∈ ZFSet.omega, ∃ p ∈ C, ∃ v ∈ M, x = pair (pair i p) v

private def Entry (M C H x e : ZFSet.{0}) : Prop :=
  ∃ i ∈ ZFSet.omega, ∃ p ∈ C, ∃ v ∈ M, ∃ j ∈ M, ∃ z ∈ M,
    x = pair (pair i p) v ∧ pair i j ∈ H ∧ OrdTest M C v j z ∧ e = pair z p

variable {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ markedSentences, s.Realize M []) (hw : ZFSet.omega ∈ M)

include P hM h hw in
private theorem graph_name {U : ZFSet.{0}} (hu : U ∈ M) :
    ∃ T ∈ M, ∀ (z : ZFSet.{0}) (p : P.Conditions), pair z p.val ∈ T ↔
      ∃ i : ℕ, ∃ v ∈ M, pair (pair (nat i) p.val) v ∈ U ∧
        z = ord P v (checkName P (nat i)) := by
  have ev (s : Formula) (hs : s ∈ markedSentences) : s.eval M [] :=
    (realize_iff P (hM.base P) s (markedClosed s hs)).mp (h s hs)
  have C := hM.checkFragment P
  have B := C.toGroundBase
  obtain ⟨H,hH,cov⟩ := checkGraph P C hw
  have checks := (CheckFormula.entry P (CheckFormula.correct P B cov.1)
    (CheckFormula.canonical P B cov)).2.2
  have S : DecisionFormula.Separate M U (Typed M P.carrier) :=
    ev triples (.head _) _ hw _ P.carrier_mem _ hu
  obtain ⟨D,hD,spec⟩ := S
  have R : CheckFormula.Replace M (Entry M P.carrier H) :=
    ev entries (.tail _ (.head _)) _ hw _ P.carrier_mem _ hH
  have output (i) (hi : i ∈ ZFSet.omega) (p) (hp : p ∈ P.carrier) (v) (hv : v ∈ M) :
      pair (ord P v (checkName P i)) p ∈ M ∧
      Entry M P.carrier H (pair (pair i p) v) (pair (ord P v (checkName P i)) p) := by
    have hj := checkName_mem P C (P.down hw hi)
    have hz := up_mem P B (up_mem P B hv hv) (up_mem P B hv hj)
    exact ⟨B.pair hz (P.down P.carrier_mem hp),i,hi,p,hp,v,hv,_,hj,_,hz,rfl,
      checks i hi,(ord_iff P B hv hj hz).mpr rfl,rfl⟩
  have unique (i p v e) (he : Entry M P.carrier H (pair (pair i p) v) e) :
      e = pair (ord P v (checkName P i)) p := by
    obtain ⟨i',_,p',_,v',hv,j,hj,z,hz,eq,hij,test,rfl⟩ := he
    obtain ⟨ep,rfl⟩ := pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ep
    rw [(ord_iff P B hv hj hz).mp test,CheckFormula.value_eq P B cov.1 hij]
  obtain ⟨T,hT,t⟩ := R D hD (by
    intro x hx
    obtain ⟨i,hi,p,hp,v,hv,rfl⟩ := ((spec _ (P.down hD hx)).mp hx).2
    have ho := output i hi p hp v hv
    exact ⟨_,ho.1,ho.2,fun e _ => unique i p v e⟩)
  refine ⟨T,hT,fun z p => ?_⟩
  constructor
  · intro he
    obtain ⟨x,hx,hxz⟩ := (t _ (P.down hT he)).mp he
    obtain ⟨hxU,i,hi,q,_,v,hv,rfl⟩ := (spec _ (P.down hD hx)).mp hx
    obtain ⟨n,rfl⟩ := Pool.omega_cases hi
    obtain ⟨ez,rfl⟩ := pair_inj.mp (unique _ _ _ _ hxz)
    exact ⟨n,v,hv,hxU,ez⟩
  · rintro ⟨i,v,hv,hU,rfl⟩
    have ho := output _ (nat_omega i) _ p.property v hv
    have hx := (spec _ (P.down hu hU)).mpr ⟨hU,_,nat_omega i,_,p.property,v,hv,rfl⟩
    exact (t _ ho.1).mpr ⟨_,hx,ho.2⟩

private def Test (t c D e : ZFSet.{0}) : Prop :=
  ∃ i ∈ ZFSet.omega, ∃ k ∈ ZFSet.omega, ∃ y ∈ sUnion (sUnion D),
    e = pair y i ∧ pair (pair i i) k ∈ t ∧ k ∈ c

private theorem test_iff {t D c y : ZFSet.{0}} {i : ℕ}
    (tab : ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ t ↔ Nat.pair i j = k)
    (he : pair y (nat i) ∈ D) :
    Test t c D (pair y (nat i)) ↔ nat (Nat.pair i i) ∈ c := by
  constructor
  · rintro ⟨j,_,k,hk,z,_,eq,ht,hc⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    obtain ⟨n,rfl⟩ := Pool.omega_cases hk
    rwa [(tab i i n).mp ht]
  · exact fun hc => ⟨_,nat_omega i,_,nat_omega (Nat.pair i i),_,child_bound he,
      rfl,(tab i i _).mpr rfl,hc⟩

end Marked

theorem marked_of_sentences {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ markedSentences, s.Realize M []) (hp : ∀ s ∈ poolSentences, s.Realize M [])
    (hw : ZFSet.omega ∈ M) {G : Set P.Conditions} (hG : Generic P G)
    (B : BoundedOps (extension P G)) (hv : ∀ t ∈ M, val P G t ∈ extension P G)
    {c U : ZFSet.{0}} (hc : c ∈ extension P G) (hu : U ∈ M) :
    ∃ d ∈ extension P G, ∀ e, e ∈ d ↔
      ∃ i : ℕ, nat (Nat.pair i i) ∈ c ∧ ∃ p ∈ G, ∃ v ∈ M,
        pair (pair (nat i) p.val) v ∈ U ∧ e = pair (val P G v) (nat i) := by
  obtain ⟨T,hT,spec⟩ := graph_name P hM h hw hu
  let D := val P G T
  have hD : D ∈ extension P G := hv T hT
  have raw (e : ZFSet.{0}) : e ∈ D ↔ ∃ i : ℕ, ∃ p ∈ G, ∃ v ∈ M,
      pair (pair (nat i) p.val) v ∈ U ∧ e = pair (val P G v) (nat i) := by
    rw [show D = val P G T from rfl,mem_val]
    constructor
    · rintro ⟨z,p,hz,hpg,rfl⟩
      obtain ⟨i,v,hvm,he,rfl⟩ := (spec z p).mp hz
      exact ⟨i,p,hpg,v,hvm,he,by rw [val_ord P hG.nonempty,val_checkName P G hG.nonempty]⟩
    · rintro ⟨i,p,hpg,v,hvm,he,rfl⟩
      exact ⟨_,p,(spec _ p).mpr ⟨i,v,hvm,he,rfl⟩,hpg,
        by rw [val_ord P hG.nonempty,val_checkName P G hG.nonempty]⟩
  obtain ⟨t,ht,tab⟩ := pairTable P hM hp hw
  have hte := ground_subset_extension P (hM.checkFragment P) hG ht
  have hf := B.sUnion (B.sUnion hD)
  have hw' := B.infinity
  have hd := B.transfer (markF (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) 5)
    (by decide) [sUnion (sUnion D),c,t,ZFSet.omega]
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro _ (rfl | rfl | rfl | rfl) <;> assumption)
    hD (Test t c D) (fun _ _ => Iff.rfl)
  refine ⟨_,hd,fun e => ?_⟩
  rw [mem_sep]
  constructor
  · rintro ⟨he,hm⟩
    obtain ⟨i,p,hp',v,hv',hU,rfl⟩ := (raw e).mp he
    exact ⟨i,(test_iff tab he).mp hm,p,hp',v,hv',hU,rfl⟩
  · rintro ⟨i,hm,p,hp',v,hv',hU,rfl⟩
    have he := (raw _).mpr ⟨i,p,hp',v,hv',hU,rfl⟩
    exact ⟨he,(test_iff tab he).mpr hm⟩

end IU1082.Conventional
