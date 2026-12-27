import IU885Assoc

/-! A finite two-row cylinder test in the model's own powersets. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {n m r s z r' s' z' U k : M}

theorem below_half (i j : Index M) (b : Bool) :
    (push b i).val ∈ₘ (low j).val ↔ i.val ∈ₘ j.val := by
  refine ⟨fun a => ?_,fun t => push_lt (x:=i) (y:=j) t b false⟩
  rcases nat_compare _ i.property _ j.property with h|h|h
  · exact h
  · obtain rfl : i = j := Subtype.ext h
    cases b
    · exact (mem_irrefl _ a).elim
    · exact (mem_irrefl _ (nat_trans _ (low i).property _ a _ (successor_mem _))).elim
  · exact (mem_irrefl _ (nat_trans _ (low j).property _ a _
      (push_lt (x:=j) (y:=i) h false b))).elim

theorem join_in_word (a : Interleave r s z) (i : Index M) (hr : Sub r i.val)
    (hs : Sub s i.val) : Sub z (low i).val := by
  intro t u
  obtain ⟨b,j,w⟩ := Column.split (⟨t,a.1 t u⟩ : Index M)
  have e : t = (push b j).val := congrArg Subtype.val w
  rw [e] at u ⊢
  apply (below_half j i b).mpr
  cases b
  · exact hr _ ((read_even a j).mp u)
  · exact hs _ ((read_odd a j).mp u)

theorem join_agree (a : Interleave r s z) (a' : Interleave r' s' z')
    (i : Index M) (h : Agree i.val r r') (k : Agree i.val s s') :
    Agree (low i).val z z' := by
  intro t u
  obtain ⟨b,j,w⟩ := Column.split (⟨t,nat_sub _ (low i).property _ u⟩ : Index M)
  have e : t = (push b j).val := congrArg Subtype.val w
  rw [e] at u ⊢
  have v := (below_half j i b).mp u
  cases b
  · exact (read_even a j).trans ((h _ v).trans (read_even a' j).symm)
  · exact (read_odd a j).trans ((k _ v).trans (read_odd a' j).symm)

theorem split_join (a : Interleave r s z) (a' : Interleave r' s' z')
    (i : Index M) (h : Agree (low i).val z z') :
    Agree i.val r r' ∧ Agree i.val s s' := by
  constructor
  · intro j k
    let x : Index M := ⟨j,nat_sub _ i.property _ k⟩
    exact (read_even a x).symm.trans ((h _ ((below_half x i false).mpr k)).trans (read_even a' x))
  · intro j k
    let x : Index M := ⟨j,nat_sub _ i.property _ k⟩
    exact (read_odd a x).symm.trans ((h _ ((below_half x i true).mpr k)).trans (read_odd a' x))

theorem agree_eq (a : Sub r n) (b : Sub s n) (h : Agree n r s) : r = s :=
  ZF.ext fun _ => ⟨fun k => (h _ (a _ k)).mp k,fun k => (h _ (b _ k)).mpr k⟩

theorem split_word (i : Index M) (hz : Sub z (low i).val) :
    ∃ r s, Sub r i.val ∧ Sub s i.val ∧ Interleave r s z := by
  obtain ⟨R,u⟩ := push_rep (M:=M) false
  obtain ⟨S,v⟩ := push_rep (M:=M) true
  obtain ⟨r,a,d⟩ := sep i.val (fun j => ∃ l, edge R j l ∧ l ∈ₘ z) (by iu884_formula)
  obtain ⟨s,b,e⟩ := sep i.val (fun j => ∃ l, edge S j l ∧ l ∈ₘ z) (by iu884_formula)
  have read {B X : M} {c : Bool} (p : Represents B (push c)) (t : Sub X i.val)
      (q : ∀ j, j ∈ₘ i.val → (j ∈ₘ X ↔ ∃ l, edge B j l ∧ l ∈ₘ z))
      (j : Index M) : (push c j).val ∈ₘ z ↔ j.val ∈ₘ X := by
    refine ⟨fun k => (q _ ((below_half _ _ _).mp (hz _ k))).mpr ⟨_,p.2 j,k⟩,?_⟩
    intro k
    obtain ⟨l,m,w⟩ := (q _ (t _ k)).mp k
    rwa [← (p.atEdge j _).mp m]
  refine ⟨r,s,a,b,sub_trans hz (nat_sub _ (low i).property),?_⟩
  intro x hx
  let j : Index M := ⟨x,hx⟩
  exact ⟨_,_,twice_graph.value.mp (low_edge j),mem_succ _,read u a d j,read v b e j⟩

def WordJoin (p z : M) := ∃ r s, IsOP r s p ∧ Interleave r s z

set_option maxHeartbeats 2500000 in
theorem word_join_bijection (i : Index M) :
    ∃ f, Bijection f (prod (power i.val) (power i.val)) (power (low i).val) ∧
      ∀ x y, edge f x y ↔ x ∈ₘ prod (power i.val) (power i.val) ∧ WordJoin x y := by
  have t (p : M) (k : p ∈ₘ prod (power i.val) (power i.val)) :
      ∃ z, z ∈ₘ power (low i).val ∧ WordJoin p z := by
    obtain ⟨r,s,a,b,rfl⟩ := prod_elim k
    obtain ⟨z,h⟩ := interleave_exists r s
    exact ⟨z,power_spec.mpr (join_in_word h i (power_spec.mp a) (power_spec.mp b)),
      r,s,op_spec.mpr rfl,h⟩
  have u (p x y : M) (a : WordJoin p x) (b : WordJoin p y) : x = y := by
    obtain ⟨r,s,w,h⟩ := a
    obtain ⟨r',s',w',h'⟩ := b
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp w).symm.trans (op_spec.mp w'))
    exact interleave_unique h h'
  obtain ⟨f,g,w⟩ := graph_of WordJoin (by iu884_formula) t (fun p _ => u p)
  refine ⟨f,⟨g,?_,?_⟩,w⟩
  · intro x y z hx hy
    obtain ⟨a,r,s,p,h⟩ := (w _ _).mp hx
    obtain ⟨b,r',s',p',h'⟩ := (w _ _).mp hy
    rw [op_spec.mp p] at a ⊢
    rw [op_spec.mp p'] at b ⊢
    obtain ⟨e,l⟩ := split_join h h' i (fun _ _ => Iff.rfl)
    rw [agree_eq (power_spec.mp (op_mem.mp a).1) (power_spec.mp (op_mem.mp b).1) e,
      agree_eq (power_spec.mp (op_mem.mp a).2) (power_spec.mp (op_mem.mp b).2) l]
  · intro z hz
    obtain ⟨r,s,a,b,h⟩ := split_word i (power_spec.mp hz)
    exact ⟨_,(w _ _).mpr ⟨op_mem.mpr ⟨power_spec.mpr a,power_spec.mpr b⟩,
      r,s,op_spec.mpr rfl,h⟩⟩

def PairForced (n U r s : M) := ∀ a b t, Tape a → Tape b → Agree n r a → Agree n s b →
  Interleave a b t → t ∈ₘ U

set_option maxHeartbeats 3500000 in
theorem grid_cost (hn : n ∈ₘ ωₘ) (h : OpenBound ωₘ U (num 1) k) :
    ∃ V, Embeds (prod k V) (prod (power n) (power n)) ∧
      ∀ r s, r ∈ₘ power n → s ∈ₘ power n → PairForced n U r s → edge V r s := by
  let i : Index M := ⟨n,hn⟩
  obtain ⟨f,g,l⟩ := word_join_bijection i
  obtain ⟨V,a,w⟩ := sep (prod (power n) (power n))
    (fun p => ∃ r s, IsOP r s p ∧ PairForced n U r s) (by iu884_formula)
  obtain ⟨B,b,v⟩ := g.inj.image a
  obtain ⟨_,e⟩ := g.inj.restrict a v
  have c : CylinderIn ωₘ (low i).val B U := by
    rintro t ht ⟨z,hz,m⟩
    obtain ⟨p,hp,k'⟩ := (v z).mp hz
    obtain ⟨r,s,o,q⟩ := (w p (a p hp)).mp hp
    obtain ⟨_,r',s',o',j⟩ := (l _ _).mp k'
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp o).symm.trans (op_spec.mp o'))
    obtain ⟨x,y,ex,ey,xy⟩ : ∃ x y, Tape x ∧ Tape y ∧ Interleave x y t := by
      obtain ⟨R,d⟩ := push_rep (M:=M) false
      obtain ⟨S,u⟩ := push_rep (M:=M) true
      obtain ⟨x,ex,e'⟩ := sep ωₘ (fun a => ∃ j, edge R a j ∧ j ∈ₘ t) (by iu884_formula)
      obtain ⟨y,ey,h'⟩ := sep ωₘ (fun a => ∃ j, edge S a j ∧ j ∈ₘ t) (by iu884_formula)
      have read {B X : M} {d' : Bool} (v : Represents B (push d'))
          (e'' : ∀ j, j ∈ₘ ωₘ → (j ∈ₘ X ↔ ∃ b, edge B j b ∧ b ∈ₘ t))
          (j : Index M) : (push d' j).val ∈ₘ t ↔ j.val ∈ₘ X := by
        rw [e'' _ j.property]
        refine ⟨fun k => ⟨_,v.2 j,k⟩,?_⟩
        rintro ⟨l',m',k⟩
        rwa [← (v.atEdge j _).mp m']
      refine ⟨x,y,ex,ey,ht,fun a ha => ?_⟩
      let x' : Index M := ⟨a,ha⟩
      exact ⟨_,_,twice_graph.value.mp (low_edge x'),mem_succ _,read d e' x',read u h' x'⟩
    have eq : Agree (low i).val z t := fun j hj => (m j).trans (and_iff_left hj)
    have e' := split_join j xy i eq
    exact q x y t ex ey e'.1 e'.2 xy
  have u := (h (low i).val B (nat_sub _ (low i).property) (ordinal_finite (low i).property) b c)
  refine ⟨V,((self_emb k).mul e.emb).trans (u.trans ((unit_left _).trans g.emb_rev)),?_⟩
  intro r s hr hs q
  exact edge_iff.mpr ((w _ (op_mem.mpr ⟨hr,hs⟩)).mpr ⟨r,s,op_spec.mpr rfl,q⟩)

end InvariantsUniversality.Internal884.Q885
