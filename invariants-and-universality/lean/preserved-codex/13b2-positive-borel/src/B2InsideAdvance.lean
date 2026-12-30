import B2InsideRecursion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

def stepClosed (V : ZFCModel.{0}) (I : V.obj → Prop) (B : V.obj) :=
  ∀ U W, I U → sharpMarkedDefBase V B U W → I W

theorem priorStages.advance (h : SharpActualInnerZF V I) (c : priorStages V I B a)
    (ip : I p) (e : stepExpressed V I p B) (cl : stepClosed V I B) (o : V.Ordinal a) :
    ∃ y, I y ∧ insidePoint V I B a y := by
  obtain ⟨G,g,q⟩ := insidePoint.graph h ip e o
  have st := c.stock h o q
  obtain ⟨x,F,⟨_,_,rfl,m,t⟩,w⟩ := sharp_marked_stage_exists V B a o
  have rows : rowStock V B a F := fun i u =>
    ⟨⟨_,(m.2 i ((V.mem_succ _ _).mpr (.inl u))).2⟩,t i⟩
  have eq (i) (r : V.mem i a) (z) : V.atPair F i z ↔ V.atPair G i z := by
    constructor
    · intro v
      obtain ⟨y,u⟩ := (st _ r).1
      exact (rows.agree o st _ r _ _ v u).symm ▸ u
    intro v
    obtain ⟨y,u⟩ := (rows _ r).1
    exact rows.agree o st _ r _ _ u v ▸ u
  have rule := rule_reindex (t _ _ w) eq
  refine ⟨x,?_,G,g,st,rule⟩
  by_cases l : ∃ i, V.mem i a ∧ a = V.succ i
  · obtain ⟨i,u,d⟩ := l
    obtain ⟨z,iz,b⟩ := c _ u
    exact cl _ _ iz (rule.1 i z u d ((q _ _).mpr ⟨u,iz,b⟩))
  obtain ⟨y,iy,r⟩ := insidePoint.limit h ip e o q
  have eq' : y = x := V.laws.ext _ _ fun z => (r z).trans (rule.2 l z).symm
  exact eq' ▸ iy

theorem insidePoint.total (h : SharpActualInnerZF V I) (ip : I p) (e : stepExpressed V I p B)
    (cl : stepClosed V I B) (o : V.Ordinal a) : ∃ y, I y ∧ insidePoint V I B a y := by
  have d : insideDef V I p (fun s => ¬ ∃ y, I y ∧ insidePoint V I B (s 0) y) := by
    apply insideDef.neg
    apply insideDef.exists
    exact insideDef.point h e 1 0
  obtain ⟨K,l,r⟩ := d.cut (s := V.env p) h ip (h.ordinals _ (sharp_succ_ordinal o)) (fun _ => ip)
  by_contra no
  have b := (r _).mpr ⟨(V.mem_succ a a).mpr (.inr rfl),no⟩
  obtain ⟨i,_,t,w⟩ := h.foundation _ l (nonempty_set b)
  obtain ⟨iS,bad⟩ := (r _).mp t
  have oi := ord_mem (sharp_succ_ordinal o) iS
  have earlier : priorStages V I B i := fun j m => Classical.byContradiction fun a =>
    w j m ((r _).mpr ⟨(sharp_succ_ordinal o).1 _ iS _ m,a⟩)
  exact bad (earlier.advance h ip e cl oi)

end IU13B2.Dyadic.InternalTree.Loom
