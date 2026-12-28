import CanvasLaw1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}

namespace Plan
variable (a : Plan V)

theorem prior {H J : V.obj} (s : Prior V a.X H J r) (hz : V.mem z r) :
    ∀ q, a.earlier H z q ↔ a.earlier J z q :=
  fun q => and_congr_right (fun h => s z hz q h)

theorem unchanged {H J : V.obj} (s : Prior V a.X H J r) (hz : V.mem z r) :
    a.law H z i x y p → a.law J z i x y p := by
  rintro ⟨q,u,l,v|v⟩
  · exact ⟨q,(a.prior s hz _).mp u,l,.inl v⟩
  exact ⟨q,(a.prior s hz _).mp u,l,.inr ⟨v.1,
    fun t f => v.2 t ((a.prior s hz _).mpr f)⟩⟩

theorem recursor : ∃ H, Recurs V a.X a.rule H V.omegaTwo := by
  apply recurse (inf_two V).1.1 a.X a.ruleDP
  have go {H J r p} (s : Prior V a.X H J r) (w : a.rule H r p) : a.rule J r p := by
    refine ⟨w.1,?_⟩
    intro z hz i y u l m
    have v := w.2 _ hz _ _ u l m
    exact ⟨a.unchanged s hz v.1,a.unchanged s hz v.2⟩
  exact fun _ _ _ _ s _ _ => ⟨go s,go (fun _ h _ i => (s _ h _ i).symm)⟩

end Plan

structure System (V : ZFCModel.{0}) extends Plan V where
  H : V.obj
  recs : Recurs V X toPlan.rule H V.omegaTwo

theorem system (h : Prepared V T) : ∃ g : System V, g.T = T := by
  obtain ⟨a,rfl⟩ := plan h
  obtain ⟨H,r⟩ := a.recursor
  exact ⟨⟨a,H,r⟩,rfl⟩

namespace System
variable (g : System V)

def cut (r : V.obj) : Poset V where
  valid p := Raw V g.T g.R p ∧ g.rule g.H r p
  below := Strong V
  refl := fun p _ => Canvas.refl V p
  trans := fun _ _ _ a b => Strong.trans a b

abbrev full := g.cut V.omegaTwo

theorem earlier_iff (h : V.mem z V.omegaTwo) :
    g.earlier g.H z p ↔ (g.cut z).valid p := by
  exact ⟨fun ⟨m,u⟩ => ⟨(g.tiles _).mp m,(g.recs _ h p m).mp u⟩,
    fun ⟨m,u⟩ => ⟨(g.tiles _).mpr m,(g.recs _ h p ((g.tiles _).mpr m)).mpr u⟩⟩

theorem coded (r : V.obj) : Coded V (g.cut r) := by
  obtain ⟨A,u⟩ := V.defineSet g.X (g.rule g.H r)
    (g.ruleDP (DF.const _ _) (DF.const _ _) (DF.input _))
  obtain ⟨L,l⟩ := V.defineRel A A (Strong V) (strongDP V (DF.here _).up (DF.here _))
  exact ⟨A,L,fun p => (u p).trans (and_congr_left (fun _ => g.tiles _)),l⟩

theorem small (r : V.obj) : OrderSize (g.cut r) g.T :=
  upper_bound (g.coded r) g.size fun _ h => (g.tiles _).mpr h.1

theorem below_full (w : (g.cut r).valid p) : g.full.valid p := by
  refine ⟨w.1,w.1.2.2.1.1,?_⟩
  intro z _ i y u a b
  exact w.2.2 _ (w.2.1 _ (w.1.pt a).2) _ _ u a b

theorem reduce (h : g.full.valid p) (s : V.sub (vertices V p) r) :
    (g.cut r).valid p := by
  refine ⟨h.1,s,?_⟩
  intro z _ i y u a b
  exact h.2.2 _ (h.1.2.2.1.1 _ (h.1.pt a).2) _ _ u a b

theorem top (r : V.obj) {A} (s : Region V A g.T) :
    (g.cut r).valid (tile V A V.empty V.empty V.empty) := by
  have n : ∀ x, ¬V.mem x V.empty := V.laws.empty_spec
  have d : Region V V.empty V.omegaTwo := ⟨fun _ h => (n _ h).elim,sub_bound fun _ h => (n _ h).elim⟩
  change Raw V _ _ _ ∧ _
  simp only [Raw,Plan.rule,tile,stages,vertices,ink,bits,π₀_pair,π₁_pair]
  exact ⟨⟨trivial,s,d,fun _ h => (n _ h).elim,fun _ h => (n _ h).elim,fun _ h => (n _ h).elim⟩,
    fun _ h => (n _ h).elim,fun _ _ _ _ _ h => (n _ h).elim⟩

end System
end Canvas
end
end IU1634.Native
