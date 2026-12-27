import IU891UniformChildren
import IU891BudgetOuterNull
import IU881Numeric
import J821Final

/-! Use the original tag's selection theorem on a total last-tape
    relation. Its exceptional set is small in the actual scheduled law. -/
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

def TotalOn (i : N M) (A R : M.obj) :=
  ∀ z, MapTo z i.v (bits M) → M.mem z A → ∃ y, M.mem y (bits M) ∧ Get R z y

def request (x A R : M.obj) (i : N M) (v r : Real M) :=
  (M.mem (snoc i x (encode v)) A ∧ Get R (snoc i x (encode v)) (encode r)) ∨
  (¬ M.mem (snoc i x (encode v)) A ∧ r.v = M.empty)

theorem row_relation (hx : MapTo x i.v (bits M)) (h : TotalOn (S i) A R) :
    ∃ Y, IU821FO.Typed M Y ∧ IU821FO.Total M Y ∧
      ∀ v r, Rel Y v r → request x A R i v r := by
  let P := fun p => ∃ v r : Real M, p = M.ordered v.v r.v ∧ request x A R i v r
  have dp : D (base M) P := by
    unfold P request
    simp only [get_iff]
    apply D.exR
    apply D.exR
    have v := (RV.view (V.last (base M))).up
    have r := RV.view (V.last (base M).up)
    have z := snocV (Num.const i) (V.const x) (vEncode v)
    have a := z.mem (V.const A)
    exact ((V.root M).up.up.eq (v.v.ord r.v)).and
      ((a.and ((z.ord (vEncode r)).mem (V.const R))).or
        (a.neg.and (r.v.eq (V.const M.empty))))
  obtain ⟨Y,hY⟩ := sep (cross M (IU882.C M) (IU882.C M)) dp
  refine ⟨Y,fun p hp => ?_,fun v => ?_,fun v r e => ?_⟩
  · obtain ⟨v,r,t,_⟩ := ((hY p).mp hp).2
    exact ⟨v,r,t⟩
  · have a : ∃ r, request x A R i v r := by
      by_cases m : M.mem (snoc i x (encode v)) A
      · have hz := (child_data hx (append_child hx (bit_mem v))).1
        obtain ⟨y,hy,g⟩ := h _ hz m
        exact ⟨decode M y,.inl ⟨m,by rwa [encode_decode ((bits_spec y).mp hy)]⟩⟩
      · exact ⟨⟨M.empty,fun _ t => (M.empty_spec _ t).elim⟩,.inr ⟨m,rfl⟩⟩
    obtain ⟨r,hr⟩ := a
    exact ⟨r,(hY _).mpr ⟨in_cross ((IU882.C_spec _).mpr ⟨v,rfl⟩)
      ((IU882.C_spec _).mpr ⟨r,rfl⟩),v,r,rfl,hr⟩⟩
  · obtain ⟨a,b,t,f⟩ := ((hY _).mp e).2
    obtain ⟨u,w⟩ := op_inj (M:=M) t
    rwa [← Real.ext u,← Real.ext w] at f

def measureError (E : Real M) :=
  cut M (bits M) fun y => AllOpen E (decode M y)

theorem measure_error_mem : M.mem y (measureError E) ↔
    M.mem y (bits M) ∧ AllOpen E (decode M y) :=
  mem_cut _ (IU821FO.allOpenD (RV.const _) (vDecode (V.root _))) _

theorem measure_small (hm : IU822Internal.fairCoin μ) (e : IU821FO.Small E) :
    Small μ (measureError E) (bits M) M.omega := by
  have ne : ¬ IU.SmallTests.EmptySet μ := by
    obtain ⟨s,hs,g,_⟩ := as_probability (graph_cantor M) hm.1
    obtain ⟨_,p,_,hp⟩ := g.2.1 M.empty ((hs _).mpr (Budget.empty_borel M))
    exact fun empty => empty p hp
  refine .inr ⟨ne,native_outer_null M μ hm _ (fun _ h => (measure_error_mem.mp h).1) ?_⟩
  apply IU881.Freeze.thin_to_fair
  intro k
  refine ⟨E,(IU821FO.bound_iff E k).mpr ((IU821FO.small_iff E).mp e k),?_⟩
  intro v hv
  have f := (measure_error_mem.mp hv).2
  rw [decode_encode] at f
  exact f k

theorem row_code (ad : AD M) (hm : IU822Internal.fairCoin μ)
    (tag : q = μ ∨ q = M.empty) (hx : MapTo x i.v (bits M)) (h : TotalOn (S i) A R) :
    ∃ C : Real M, ∃ e, Borel (reader C) C ∧ Small q e (bits M) M.omega ∧
      ∀ v : Real M, ¬ M.mem (encode v) e → M.mem (snoc i x (encode v)) A →
        Get R (snoc i x (encode v)) (answer (encode C) (encode v)) := by
  obtain ⟨Y,ty,tot,rule⟩ := row_relation hx h
  have use (C : Real M) {G} (b : Borel G C) (v : Real M) (r : Rel Y v (eval G v))
      (a : M.mem (snoc i x (encode v)) A) :
      Get R (snoc i x (encode v)) (answer (encode C) (encode v)) := by
    rw [answer_read,decode_encode,reader_eq b]
    exact ((rule _ _ r).resolve_right fun e => e.1 a).2
  have both := IU821FO.printed_local_selection_821 M ad Y ty tot
  rcases tag with rfl|rfl
  · obtain ⟨G,C,E,b,d,r⟩ := both.1
    refine ⟨C,measureError E,by rwa [reader_eq b],measure_small hm d,fun v ev => ?_⟩
    apply use C b v
    exact r _ _ (fun u => ev (measure_error_mem.mpr ⟨bit_mem _,by rwa [decode_encode]⟩))
      (eval_rel b v)
  · obtain ⟨G,C,E,b,d,r⟩ := both.2
    refine ⟨C,errorSet E,by rwa [reader_eq b],.inl ⟨M.empty_spec,error_meager d⟩,
      fun v ev => ?_⟩
    apply use C b v
    apply r _ _ _ (eval_rel b v)
    exact byContradiction fun u => ev (error_mem.mpr ⟨bit_mem _,by rwa [decode_encode]⟩)

end IU891.Timed.Uniform
