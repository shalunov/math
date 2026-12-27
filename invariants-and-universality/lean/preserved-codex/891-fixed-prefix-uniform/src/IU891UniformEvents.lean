import IU891UniformResponse

/-! A graph of success events on precisely the genuine real Borel codes.
    A second separation makes the ordered last-step condition a relation
    available to the earlier prefix. -/
open IU823FO IU881 Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get Sub BorelSet Probability Large Child Miss Small PowerOf)
open IU821FO (AllOpen Dense Borel Rel)
open IU891.Ordered
open IU891.RandomSection (eval eval_rel)
noncomputable section
namespace IU891.Timed.Uniform
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {X Y U P O A B R L H F G x y z b c s t p q e a μ : M.obj}
variable {n i k m : N M} {W T : Word M} {u v r C E : Real M}
variable {Γ : Type u} {Δ : Ctx M Γ} {f g h : Γ → M.obj} {d j : Γ → N M}

def event (A R : M.obj) (i : N M) (c : M.obj) :=
  cut M A fun z => Get R z (answer c (read M z i.v))

theorem eventV (A R : M.obj) (i : N M) (c : V Δ f) :
    V Δ (fun t => event A R i (f t)) := by
  unfold event
  simp only [get_iff]
  exact vcut (p:=fun t z => M.mem (M.ordered z (answer (f t) (read M z i.v))) R)
    (V.const A) (((V.last Δ).ord (answerV c.up ((V.last Δ).rd (V.const _)))).mem (V.const _))

theorem event_mem : M.mem z (event A R i c) ↔
    M.mem z A ∧ Get R z (answer c (read M z i.v)) := by
  unfold event
  simp only [get_iff]
  exact mem_cut _ (((V.root M).ord
    (answerV (V.const _) ((V.root M).rd (V.const _)))).mem (V.const _)) _

def codes (M : Model.{u}) :=
  cut M (bits M) fun c => Borel (reader (decode M c)) (decode M c)

theorem code_mem : M.mem c (codes M) ↔
    M.mem c (bits M) ∧ Borel (reader (decode M c)) (decode M c) :=
  mem_cut _ (IU821FO.borelD (readerV (vDecode (V.root M))) (vDecode (V.root M))) _

def events (A R : M.obj) (i : N M) :=
  graphOn M (codes M) (event A R i)

theorem events_get : Get (events A R i) c t ↔ M.mem c (codes M) ∧ t = event A R i c := by
  rw [get_iff,events,mem_graph _ (eventV A R i (V.root M))]
  constructor
  · rintro ⟨d,a,h⟩
    obtain ⟨rfl,e⟩ := op_inj (M:=M) h
    exact ⟨a,e⟩
  · exact fun ⟨h,e⟩ => ⟨_,h,by rw [e]⟩

open IU.SmallTests (param arg OP)
open scoped IU.SmallTests

theorem earlier_relation (P A R : M.obj) (i : N M) :
    ∃ Y, ∀ x c, MapTo x i.v (bits M) →
      (Get Y x c ↔ M.mem c (codes M) ∧
        IU.SmallTests.Step P (event A R i c) x i.v (bits M) M.omega) := by
  let Z := cross M (histories i) (bits M)
  let G := events A R i
  obtain ⟨Y,hY⟩ := (zf M).cut Z (fun v => ∃ x c t,
    OP (v arg) x c ∧ Get (v (IU.SmallTests.param G)) c t ∧
      IU.SmallTests.Step (v (IU.SmallTests.param P)) t x (v (IU.SmallTests.param i.v)) (v (IU.SmallTests.param (bits M))) (v (IU.SmallTests.param M.omega)))
    (by
      apply IU.SmallTests.D.ex; apply IU.SmallTests.D.ex; apply IU.SmallTests.D.ex
      apply IU.SmallTests.D.conj; apply IU.SmallTests.D.OP
      apply IU.SmallTests.D.conj; apply IU.SmallTests.D.Get; apply IU.SmallTests.D.Step)
  change ∀ z, M.mem z Y ↔ M.mem z Z ∧ ∃ x c t, OP z x c ∧ Get G c t ∧
    IU.SmallTests.Step P t x i.v (bits M) M.omega at hY
  refine ⟨Y,fun x c hx => ?_⟩
  rw [get_iff,hY]
  constructor
  · rintro ⟨_,a,b,t,r,f,g⟩
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) (op_iff.mp r)
    obtain ⟨m,rfl⟩ := events_get.mp f
    exact ⟨m,g⟩
  · rintro ⟨m,g⟩
    exact ⟨in_cross (member.mpr hx) (code_mem.mp m).1,x,c,_,ordered _ _,
      events_get.mpr ⟨m,rfl⟩,g⟩

end IU891.Timed.Uniform
