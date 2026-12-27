import IU11122SignedRayProbability

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

open IU11121.Forcing.Syntax

/-- A formula with no application symbol. Every member is a typed
pair and each input has exactly one entry. -/
def TotalGraphFormula (f X Y : Nat) : Formula :=
  both
    (.all (.imp (.mem 0 (f+1)) (ex (ex (both (.mem 1 (X+3))
      (both (.mem 0 (Y+3)) (ordered 1 0 2)))))))
    (.all (.imp (.mem 0 (X+1)) (ex (both (.mem 0 (Y+2))
      (both (entry (f+2) 1 0) (.all (.imp (entry (f+3) 2 0) (.eq 0 1))))))))

theorem raw_graph_iff :
    ((∀ t, V.mem t f → ∃ x y, V.mem x X ∧ V.mem y Y ∧ t = V.ordered x y) ∧
     ∀ x, V.mem x X → ∃ y, V.mem y Y ∧ V.atPair f x y ∧ ∀ z, V.atPair f x z → z = y) ↔
       V.Map f X Y := by
  constructor
  · rintro ⟨typed,tot⟩
    have r : V.Rel X Y f (V.atPair f) := ⟨typed,fun _ _ _ _ => Iff.rfl⟩
    exact (r.map (by
      intro i mi
      obtain ⟨y,my,e,u⟩ := tot i mi
      exact ⟨y,my,e,fun z _ => u z⟩)).1
  intro mf
  constructor
  · intro t mt
    obtain ⟨i,mi,h⟩ := mf.1 t mt
    exact ⟨i,_,mi,(mf.2 _ mi).1,h⟩
  exact fun i mi => ⟨_,(mf.2 i mi).1,(mf.2 i mi).2,fun _ e => (map_at mf e).symm⟩

theorem total_graph_holds (V : ZFCModel.{0}) (e : Nat → V.obj) (f X Y : Nat) :
    (TotalGraphFormula f X Y).holds V.mem e ↔ V.Map (e f) (e X) (e Y) := by
  simp only [TotalGraphFormula,holds_both V.toSets,holds_ex V.toSets,
    holds_entry V.toSets _ V.laws,holds_ordered V.toSets _ V.laws,Formula.holds,push]
  exact raw_graph_iff

/-- Q and L are the entire rational pool and its strict order graph. -/
def SignedOrderTable (V : ZFCModel.{0}) (Q L : V.obj) :=
  (∀ q, V.mem q Q ↔ SignedQ V q) ∧ V.Rel Q Q L (LessQ V)

theorem signed_order_table (V : ZFCModel.{0}) : ∃ Q L, SignedOrderTable V Q L := by
  obtain ⟨Q,sq⟩ := signed_pool V
  obtain ⟨L,rel⟩ := V.relate Q Q (V.env Q) (fun e => LessQ V (e 0) (e 1)) (dLessQ V 0 1)
  exact ⟨Q,L,sq,rel⟩

/-- The two parameters are checked. The quantified signed cuts may
include new reals. -/
def LineCutFormula (Q L u : Nat) : Formula :=
  both (subset u Q)
    (both (ex (both (.mem 0 (Q+1)) (.mem 0 (u+1))))
      (both (ex (both (.mem 0 (Q+1)) (.imp (.mem 0 (u+1)) .bot)))
        (both (.all (.imp (.mem 0 (Q+1)) (.imp (.mem 0 (u+1))
          (ex (both (.mem 0 (Q+2)) (both (entry (L+2) 1 0) (.mem 0 (u+2))))))))
          (.all (.imp (.mem 0 (Q+1)) (.all (.imp (.mem 0 (Q+2))
            (.imp (entry (L+2) 1 0) (.imp (.mem 0 (u+2)) (.mem 1 (u+2)))))))))))

theorem line_cut_holds (V : ZFCModel.{0}) (e : Nat → V.obj) (Q L u : Nat)
    (ord : SignedOrderTable V (e Q) (e L)) :
    (LineCutFormula Q L u).holds V.mem e ↔ SignedCut V (e u) := by
  simp only [LineCutFormula,subset,holds_both V.toSets,holds_ex V.toSets,
    holds_entry V.toSets _ V.laws,Formula.holds,push]
  constructor
  · rintro ⟨sub,hit,miss,round,down⟩
    apply (pool_cut_iff ord.1 sub).mp
    refine ⟨hit,miss,?_,?_⟩
    · intro q mq m
      obtain ⟨r,mr,edge,m'⟩ := round q mq m
      exact ⟨r,mr,(ord.2.2 _ _ mq mr).mp edge,m'⟩
    exact fun q mq r mr lt => down q mq r mr ((ord.2.2 _ _ mq mr).mpr lt)
  intro cut
  have sub : V.sub (e u) (e Q) :=
    fun q mq => (ord.1 _).mpr (cut.2.2.1 q mq).1
  obtain ⟨hit,miss,round,down⟩ := (pool_cut_iff ord.1 sub).mpr cut
  refine ⟨sub,hit,miss,?_,?_⟩
  · intro q mq m
    obtain ⟨r,mr,lt,m'⟩ := round q mq m
    exact ⟨r,mr,(ord.2.2 _ _ mq mr).mpr lt,m'⟩
  exact fun q mq r mr edge => down q mq r mr ((ord.2.2 _ _ mq mr).mp edge)

end
end IU11122
