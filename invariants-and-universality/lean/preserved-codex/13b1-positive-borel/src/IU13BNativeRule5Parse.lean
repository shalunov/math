import IU13BNativeRule5RegisterFrameParser
import IU13BNativeRule5ScopedGrammar
import IU13BNativeRule5DeriveMasks

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}} {U P Raw e k : V.obj}

/-- Decompose an actual ordered pair using transitivity alone. -/
theorem parse_pair {a b : V.obj} (tr : V.isTrans U)
    (p : V.mem (V.ordered a b) U) : V.mem a U ∧ V.mem b U := by
  have m := tr _ p (V.pair a b) ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨tr _ m _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    tr _ m _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem parse_edge (tr : V.isTrans U) (eu : V.mem e U) (t i j : V.obj) :
    Edge V U e t i j ↔ Frame.edge V e t i j :=
  ⟨fun ⟨r,_,a,b⟩ => ⟨r,a,b⟩,fun ⟨r,a,b⟩ => ⟨r,(parse_pair tr (tr _ eu _ a)).2,a,b⟩⟩

theorem parse_grammar (tr : V.isTrans U) (eu : V.mem e U)
    (prod : V.Product V.omega V.omega P) (em : V.Map e V.omega (V.power P))
    (km : V.Map k V.omega V.omega) (Child Masks : V.obj) :
    Grammar V U V.omega Child Masks e k ↔
      Frame.ranked V Child e k ∧ Frame.grammar V V.omega Masks e := by
  have ed := parse_edge tr eu
  have bound (t i : V.obj) :
      (∃ j, V.mem j V.omega ∧ Edge V U e t i j) ↔ (∃ j, Frame.edge V e t i j) :=
    ⟨fun ⟨j,_,ej⟩ => ⟨j,(ed _ _ _).mp ej⟩,
      fun ⟨j,ej⟩ => ⟨j,(Frame.edge_bounds prod em ej).2.2,(ed _ _ _).mpr ej⟩⟩
  constructor
  · rintro ⟨uni,mask,rk⟩
    refine ⟨?_,?_,?_⟩
    · intro t i j n m tc x kn km'
      obtain ⟨iw,nw⟩ := pair_domain km kn
      obtain ⟨jw,mw⟩ := pair_domain km km'
      exact rk _ tc _ iw _ jw _ nw _ mw ((ed _ _ _).mpr x) kn km'
    · intro t i j l tw x y
      obtain ⟨_,iw,jw⟩ := Frame.edge_bounds prod em x
      exact uni _ tw _ iw _ jw _ (Frame.edge_bounds prod em y).2.2
        ((ed _ _ _).mpr x) ((ed _ _ _).mpr y)
    · intro i iw
      obtain ⟨m,mm,h⟩ := mask i iw
      exact ⟨m,mm,fun t tw => (bound _ _).symm.trans (h t tw)⟩
  · rintro ⟨rk,uni,mask⟩
    refine ⟨fun t tw i _ j _ l _ x y =>
      uni _ _ _ _ tw ((ed _ _ _).mp x) ((ed _ _ _).mp y),?_,?_⟩
    · intro i iw
      obtain ⟨m,mm,h⟩ := mask i iw
      exact ⟨m,mm,fun t tw => (bound _ _).trans (h t tw)⟩
    · exact fun _ tc _ _ _ _ _ _ _ _ x kn km' => rk _ _ _ _ _ tc ((ed _ _ _).mp x) kn km'

/-- Only the code itself is required to be in U. Its two function
graphs and every edge witness then belong to U by transitivity. -/
theorem parse_of_syntax (tr : V.isTrans U) (sy : Frame.Syntax V P Raw) :
    Parse V U V.omega (V.power P) (Frame.child V) (Frame.masks V) Raw := by
  intro c cu
  constructor
  · intro cr
    obtain ⟨e,k,i,em,km,iw,rfl,rk,g⟩ := (sy.2 c).mp cr
    have ru := (parse_pair tr cu).1
    obtain ⟨eu,ku⟩ := parse_pair tr ru
    exact ⟨_,eu,_,ku,_,iw,_,ru,em,km,rfl,rfl,
      (parse_grammar tr eu sy.1 em km _ _).mpr ⟨rk,g⟩⟩
  · rintro ⟨e,eu,k,_,i,iw,r,_,em,km,rfl,rfl,gr⟩
    exact (sy.2 _).mpr ⟨e,k,i,em,km,iw,rfl,(parse_grammar tr eu sy.1 em km _ _).mp gr⟩

theorem parse_bounds {δ H : V.obj} (d : Inaccessible V δ) (h : levels V δ H)
    (sy : Frame.Syntax V P Raw) :
    V.mem (V.power P) (V.app H δ) ∧ V.mem (Frame.child V) (V.app H δ) ∧
      V.mem (Frame.masks V) (V.app H δ) := by
  obtain ⟨Q,prod,power,child,masks⟩ := derived_masks_rank d h
  have same : Q = P := V.laws.ext _ _ fun x => (prod x).trans (sy.1 x).symm
  exact ⟨same ▸ power,child,masks⟩

end IU13B1.RankClock.Rule5.Scope
