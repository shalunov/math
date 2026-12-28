import NativeObstruction1634
import NativeM31634

/-! The asymmetric obstruction itself forces the lower power bound.
An injection of the entire powerset into the proposed row labels would
provide a single host by indexing the rows of every guest. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

open IU1634.Syntax.LMSW (Obstruction Arithmetic negative negative_iff)

theorem power_gap (sub : V.sub A B) (obs : Obstruction V.toSets B A) :
    ¬V.AtMost (V.power A) B := by
  rintro ⟨F,m,u⟩
  obtain ⟨E,e⟩ := V.defineRel B B
    (fun x y => ∃ S, V.mem S (V.power A) ∧ V.atPair F S x ∧ V.mem y S) (by slots1634)
  obtain ⟨_,_,o⟩ := obs
  obtain ⟨R,_,n⟩ := o E
  have row (x) : V.mem (payload V A R x) (V.power A) :=
    (V.laws.power_spec _ _).mpr fun _ h => ((payload_iff _ _ _ _ _).mp h).1
  obtain ⟨f,fm,a⟩ := V.func B B (fun x => V.ev F (payload V A R x))
    ((DF.const _ _).ev (payloadDF A (DF.const _ _) (DF.input _))) (fun _ _ => ev_mem m (row _))
  obtain ⟨g,gm,b⟩ := V.func A B id (DF.input _) sub
  apply n
  refine ⟨f,g,fm,gm,?_⟩
  intro x y hx hy
  have r := row x
  rw [←ev_map fm hx,←ev_map gm hy,a _ hx,b _ hy,ev_map m r]
  rw [id,e.2 _ _ (m.2 _ r).1 (sub _ hy)]
  constructor
  · exact fun k => ⟨_,r,(m.2 _ r).2,(payload_iff _ _ _ _ _).mpr ⟨hy,k⟩⟩
  rintro ⟨S,hS,t,yS⟩
  have eq := u _ _ r hS (map_at m t).symm
  exact ((payload_iff _ _ _ _ _).mp (eq.symm ▸ yS)).2

theorem lower_power (sub : V.sub A B) (obs : Obstruction V.toSets B A) (n : V.Next B K) :
    V.AtMost K (V.power A) := by
  obtain ⟨S,u,_,t⟩ := critical_size n (power_gap sub obs)
  exact IU16410.ZFCModel.trans t (sub_bound u)

def NamedNegative (a : D.Choices) :=
  let o := V.ordered V.empty (base V)
  let W := carrier D.ground_codes.plain a.minimal.full o
  World D.ground_codes.plain a.minimal.full o ∧
  CorrectScale D.ground_codes.plain a.minimal.full o v ∧
  W.Equinum (W.power W.omega) W.omegaTwo ∧
  W.Equinum (W.power W.omegaOne) (inc a.minimal.full o v.c) ∧ negative W

theorem named_negative (a : D.Choices) : NamedNegative a := by
  have s := plain_scale a
  let E := model _ _ _ s.1
  have ob := obstruction _ a.top₀ s.1
  have l := lower_power (V:=E) (E.laws.omegaTwo_spec.1.1.1 _ E.laws.omegaTwo_spec.2.1) ob s.2.2.1
  have p := antisymm (M:=E) (plain_upper a) l
  have c := plain_continuum a
  exact ⟨world _ _ a.top₀,s,c,p,(negative_iff E).mpr ⟨⟨_,s.2.2.1,c,p⟩,ob⟩⟩

theorem ordinary_negative (h : Syntax.Con Syntax.ordinary) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ M.GCH ∧
      ∃ v : Scale M, ∃ D : Orders v, ∃ a : D.Choices, NamedM3 a ∧ NamedNegative a := by
  obtain ⟨M,n,g,v,D,a,_⟩ := ordinary_products h
  exact ⟨M,n,g,v,D,a,named_m3 a,named_negative a⟩

theorem con_negative (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence Syntax.negativeCode.test) := by
  obtain ⟨M,_,_,v,D,a,_,_,s,_,_,b⟩ := ordinary_negative h
  exact (Syntax.con_sentence Syntax.negativeCode).mpr ⟨model _ _ _ s.1,b⟩
end Lock
end
end IU1634.Native
