import SliceAD
namespace IU872.ZF.To823
open IU823FO
noncomputable section
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800
variable {x y t : X} {a b r : Real (face z)}

theorem twice_plus (i : N (face z)) : z.ops.Twice i.v (plus i i).v := by
  refine ⟨i.ok,(plus i i).ok,?_⟩
  intro B hB
  apply D.ind (M:=face z) (r:=fun n =>
    (face z).mem ((face z).ordered n.v (plus n n).v) B) _ _ _ i
  · have e := IU823FO.Num.norm (IU823FO.V.root (face z))
    exact (e.v.ord (e.add e).v).mem (IU823FO.V.const (M:=face z) B)
  · rw [p0]
    exact hB.1
  · intro n e
    rw [ps,sp]
    exact hB.2 _ _ n.ok (plus n n).ok e

theorem join_iff_flat (u : Reads z a x) (v : Reads z b y) (w : Reads z r t) :
    Join a b r ↔ z.ops.Flattens x y t := by
  constructor
  · intro h i j hij
    let k : N (face z) := ⟨i,hij.1⟩
    have e := (z.model.twice_props (twice_plus z k)).1 j hij
    rw [e]
    constructor
    · intro c
      rw [graph_app z (reads_graph z u) k c,graph_app z (reads_graph z w) (plus k k) c,(h k).1]
    · intro c
      change z.ops.App y k.v c ↔ z.ops.App t (S (plus k k)).v c
      rw [graph_app z (reads_graph z v) k c,graph_app z (reads_graph z w) (S (plus k k)) c,(h k).2]
  · intro h i
    obtain ⟨even,odd⟩ := h _ _ (twice_plus z i)
    exact ⟨N.ext (z.model.app_unique (z.model.space_iff.mp w.1)
      (w.2 _) ((even _).mp (u.2 i))), N.ext (z.model.app_unique (z.model.space_iff.mp w.1)
      (w.2 _) ((odd _).mp (v.2 i)))⟩

theorem reads_join (u : Reads z a x) (v : Reads z b y)
    (ht : E t z.model.tape) (flat : z.ops.Flattens x y t) :
    Reads z (IU823FO.join a b) t := by
  obtain ⟨r,w⟩ := tape_real z ht
  have e : IU823FO.join a b = r := by
    apply pick_spec ((join_iff_flat z u v w).mpr flat)
    intro r' j
    obtain ⟨t',w'⟩ := real_tape z r'
    obtain rfl := z.model.flat_unique (z.model.tape_sub _ w'.1)
      (z.model.tape_sub _ w.1) ((join_iff_flat z u v w').mp j) flat
    have eq := reads_real_unique z w' w
    cases r'; cases r
    congr
  rw [e]
  exact w

theorem join_graph (u : Reads z a x) (v : Reads z b y) :
    Graph (bit (IU823FO.join a b)) t ↔ E t z.model.tape ∧ z.ops.Flattens x y t := by
  constructor
  · intro e
    obtain ⟨d,hd,f⟩ := z.model.join_tapes u.1 v.1
    obtain rfl := e.eq (reads_graph z (reads_join z u v hd f))
    exact ⟨hd,f⟩
  · rintro ⟨ht,f⟩
    exact reads_graph z (reads_join z u v ht f)
end
end IU872.ZF.To823
