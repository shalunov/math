import SharpActualEMGuardedCodeProgram
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom.GuardedCode
variable {V : ZFCModel.{0}} {P L m n e r i k h a b A W C E S : V.obj}
  {G : SharpEMDecoder V}

abbrev root (V : ZFCModel.{0}) (e r i : V.obj) := V.ordered (V.ordered e r) i

theorem Program.code (p : Program V G.P L m e r) (iw : V.mem i V.omega) :
    V.mem (root V e r i) G.C :=
  (G.literal.2.1 _).mpr ⟨_,_,_,p.table,p.rank,iw,rfl,p.dec,p.gram⟩

theorem Program.child (p : Program V G.P L m e r) {R : V.obj} {t : Nat}
    (rel : V.Rel G.C G.C R (sharpChildRead V (sharpTag V t)))
    (edge : sharpTagAt V e (sharpTag V t) i k) :
    V.atPair R (root V e r i) (root V e r k) := by
  obtain ⟨_,iw,kw⟩ := sharp_tag_index_range p.pairs p.table edge
  exact (rel.2 _ _ (p.code iw) (p.code kw)).mpr
    ((emCompiler_sharp_literal_child_read V e r i _ _).mpr ⟨k,rfl,edge⟩)

private theorem atomRead {R : V.obj} {u v t : Nat}
    (nc : V.mem (root V e r n) G.C)
    (row : ∀ h j, sharpTagAt V e h n j ↔ Entry (V := V) (sharpTag V u) (sharpTag V v) a b h j)
    (rel : V.Rel G.C V.omega R (sharpRootRead V (sharpTag V t)))
    (edge : V.atPair R (root V e r n) i) : (t = u ∧ i = a) ∨ (t = v ∧ i = b) := by
  have raw := (emCompiler_sharp_literal_root_read V e r n _ i).mp
    ((rel.2 _ _ nc (emCompiler_sharp_rel_bound_cross rel edge).2).mp edge)
  exact ((row _ _).mp raw).imp (fun z => ⟨emCompiler_sharp_tag_injective V z.1,z.2⟩)
    (fun z => ⟨emCompiler_sharp_tag_injective V z.1,z.2⟩)

private theorem childRead {R : V.obj} {u v t : Nat}
    (nc : V.mem (root V e r n) G.C)
    (row : ∀ h j, sharpTagAt V e h n j ↔ Entry (V := V) (sharpTag V u) (sharpTag V v) a b h j)
    (rel : V.Rel G.C G.C R (sharpChildRead V (sharpTag V t)))
    (edge : V.atPair R (root V e r n) i) :
    (t = u ∧ i = root V e r a) ∨ (t = v ∧ i = root V e r b) := by
  obtain ⟨j,rfl,raw⟩ := (emCompiler_sharp_literal_child_read V e r n _ i).mp
    ((rel.2 _ _ nc (emCompiler_sharp_rel_bound_cross rel edge).2).mp edge)
  rcases (row _ _).mp raw with ⟨eq,rfl⟩|⟨eq,rfl⟩
  · exact .inl ⟨emCompiler_sharp_tag_injective V eq,rfl⟩
  · exact .inr ⟨emCompiler_sharp_tag_injective V eq,rfl⟩

theorem Program.atom (p : Program V G.P L m e r)
    (nw : V.mem n V.omega) (kw : V.mem k V.omega)
    (row : ∀ h j, sharpTagAt V e h n j ↔
      Entry (V := V) (sharpTag V 2) (sharpTag V 3) V.empty (V.succ k) h j)
    (frame : sharpEMTicketFrame V A W C E S) (am : V.Map a V.omega W)
    (bm : V.Map b V.omega W) (pb : sharpAssignmentPush V a b h) :
    V.atPair S (root V e r n) b ↔ V.mem h (V.app a k) := by
  obtain ⟨_,_,el,_,ml,mr,mk,fl,_,bd⟩ := G.literal
  obtain ⟨_,_,_,_,_,read⟩ := sharp_actual_em_slice_reader G frame
  have nc := p.code nw
  have sk := pb.2 _ _ _ kw rfl (am.2 _ kw).2
  rw [read.step _ _ nc bm]
  constructor
  · rintro (atom|⟨_,_,_,_,edge,_,_⟩|⟨⟨_,_,edge⟩,_⟩)
    · rcases atom with ⟨_,_,_,edge,_,_,_⟩|⟨u,v,x,y,lu,rv,ux,vy,xy⟩|⟨_,_,edge,_,_⟩
      · have bad := atomRead nc row el edge
        omega
      · have eu : u = V.empty := by
          rcases atomRead nc row ml lu with q|q
          · exact q.2
          · exact (by have := q.1; omega)
        have ev : v = V.succ k := by
          rcases atomRead nc row mr rv with q|q
          · exact (by have := q.1; omega)
          · exact q.2
        subst u v
        rw [← map_at bm ux,← map_at bm vy,map_at bm pb.1,map_at bm sk] at xy
        exact xy
      · have bad := atomRead nc row mk edge
        omega
    · have bad := childRead nc row fl edge
      omega
    · have bad := childRead nc row bd edge
      omega
  · intro hit
    have left := (ml.2 _ _ nc V.laws.infinity.1.1).mpr
      ((emCompiler_sharp_literal_root_read V e r n _ _).mpr
        ((row _ _).mpr (.inl ⟨rfl,rfl⟩)))
    have right := (mr.2 _ _ nc (V.laws.infinity.1.2 _ kw)).mpr
      ((emCompiler_sharp_literal_root_read V e r n _ _).mpr
        ((row _ _).mpr (.inr ⟨rfl,rfl⟩)))
    exact .inl (.inr (.inl ⟨_,_,_,_,left,right,pb.1,sk,hit⟩))

theorem Program.imp (p : Program V G.P L m e r)
    (nw : V.mem n V.omega) (aw : V.mem a V.omega) (bw : V.mem b V.omega)
    (row : ∀ h j, sharpTagAt V e h n j ↔
      Entry (V := V) (sharpTag V 5) (sharpTag V 6) a b h j)
    (frame : sharpEMTicketFrame V A W C E S) (hm : V.Map h V.omega W) :
    V.atPair S (root V e r n) h ↔
      (V.atPair S (root V e r a) h → V.atPair S (root V e r b) h) := by
  obtain ⟨_,_,el,_,ml,_,mk,fl,fr,bd⟩ := G.literal
  obtain ⟨_,_,_,_,_,read⟩ := sharp_actual_em_slice_reader G frame
  have nc := p.code nw
  rw [read.step _ _ nc hm]
  constructor
  · rintro (atom|⟨u,v,_,_,left,right,imp⟩|⟨⟨_,_,edge⟩,_⟩)
    · rcases atom with ⟨_,_,_,edge,_,_,_⟩|⟨_,_,_,_,edge,_,_,_,_⟩|⟨_,_,edge,_,_⟩
      · have bad := atomRead nc row el edge
        omega
      · have bad := atomRead nc row ml edge
        omega
      · have bad := atomRead nc row mk edge
        omega
    · have eu : u = root V e r a := by
        rcases childRead nc row fl left with q|q
        · exact q.2
        · exact (by have := q.1; omega)
      have ev : v = root V e r b := by
        rcases childRead nc row fr right with q|q
        · exact (by have := q.1; omega)
        · exact q.2
      rw [eu,ev] at imp
      exact imp
    · have bad := childRead nc row bd edge
      omega
  · exact fun imp => .inr (.inl ⟨_,_,p.code aw,p.code bw,
      p.child fl ((row _ _).mpr (.inl ⟨rfl,rfl⟩)),
      p.child fr ((row _ _).mpr (.inr ⟨rfl,rfl⟩)),imp⟩)

end IU13B2.Dyadic.InternalTree.Loom.GuardedCode
