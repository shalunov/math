import IU884Model
import IU884NativeCodedReadout
import J821Readout

namespace InvariantsUniversality.Internal884.Bind
open ZF IU884.Native IU821FO
open IU823FO (cp lo cp_inj N sn bit)
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxHeartbeats 3000000

noncomputable def tip (j k w : Index M) := cp 0 (cp j (cp k w))
def Labels (L : M) :=
  (∀ z, z ∈ₘ L → ∃ j k w : Index M, ∃ r, PrefixPattern w r ∧
    z = op (tip j k w).v (op (lo w).v r)) ∧
  ∀ x : Index M, ∀ p, edge L x.v p ↔
    ∃ j k w : Index M, ∃ r, x = tip j k w ∧ PrefixPattern w r ∧ p = op (lo w).v r

theorem terminal (C : Bitstream M) (i j k w x : Index M) :
    ¬ Child C i x (tip j k w) := by
  rintro (⟨_,_,_,_,e,_⟩|⟨_,_,_,e⟩|⟨_,_,e⟩|⟨_,e⟩) <;>
    exact sn _ (cp_inj e).1.symm

theorem children {C : Bitstream M} {i : Index M} {R : M}
    (h : ExactEdges C i R) (x y : M) :
    edge R x y ↔ ∃ a b : Index M, x = a.v ∧ y = b.v ∧ Child C i a b := by
  rw [edge_iff]
  constructor
  · intro e
    obtain ⟨a,b,t,k⟩ := (h _).mp e
    exact ⟨a,b,(op_inj t).1,(op_inj t).2,k⟩
  · rintro ⟨a,b,rfl,rfl,k⟩
    exact (h _).mpr ⟨a,b,rfl,k⟩

theorem kid {C : Bitstream M} {i : Index M} {R : M}
    (h : ExactEdges C i R) (x y : Index M) : edge R x.v y.v ↔ Child C i x y := by
  rw [children h]
  constructor
  · rintro ⟨a,b,s,t,k⟩
    rwa [N.ext s,N.ext t]
  exact fun k => ⟨_,_,rfl,rfl,k⟩

theorem node {C : Bitstream M} {i : Index M} {R L : M}
    (h : ExactEdges C i R) (l : Labels L) :
    NodeCode (op ωₘ (op R (op L (root (model M)).v))) ωₘ R L (root (model M)).v := by
  refine ⟨rfl,⟨sub_self _,?_,?_⟩,(root (model M)).ok,?_,?_⟩
  · intro z hz
    obtain ⟨x,y,rfl,_⟩ := (h z).mp hz
    exact op_mem.mpr ⟨x.ok,y.ok⟩
  · intro B b ne
    obtain ⟨x,hx,t⟩ := tree_minimum C i b ne
    exact ⟨_,hx,fun y hy e => t ⟨y,b y hy⟩ hy ((kid h _ x).mp e)⟩
  · intro x p q hp hq
    obtain ⟨j,k,w,r,dr,e⟩ := l.1 _ (edge_iff.mp hp)
    obtain ⟨rfl,rfl⟩ := op_inj e
    obtain ⟨a,b,c,s,u,d,rfl⟩ := (l.2 (tip j k w) q).mp hq
    obtain ⟨_,rfl⟩ := cp_inj (cp_inj (cp_inj u).2).2
    rw [pattern_unique dr d]
  · intro p hp
    obtain ⟨j,k,w,r,d,e⟩ := l.1 _ hp
    refine ⟨_,_,r,(tip j k w).ok,(lo w).ok,?_,e,?_⟩
    · intro u hu
      obtain ⟨a,rfl,t,_⟩ := (d _).mp hu
      exact t
    · intro y hy
      obtain ⟨a,b,_,q,t⟩ := (children h _ _).mp hy
      exact terminal C i j k w a (N.ext q ▸ t)

theorem evaluate {C a b : Bitstream M} {i : Index M} {R L : M}
    (h : ExactEdges C i R) (l : Labels L) (r : Reads C a b) :
    Evaluates (op ωₘ (op R (op L (root (model M)).v))) a.v (i.v ∈ₘ b.v) := by
  obtain ⟨v,sv,ev,rt⟩ := populated_readout C i a
  refine ⟨_,_,_,_,v,node h l,sv,rt.trans (((r i).symm).trans bit_one),?_⟩
  intro u hu
  let x : Index M := ⟨u,hu⟩
  refine (ev x).trans (or_congr ?_ (and_congr (not_congr ?_) ?_))
  · constructor
    · rintro ⟨j,k,w,t,d⟩
      obtain ⟨s,g⟩ := pattern_exists w
      exact ⟨_,_,(l.2 x _).mpr ⟨j,k,w,s,t,g,rfl⟩,(cylinder_restriction g).mp d⟩
    · rintro ⟨n,s,e,d⟩
      obtain ⟨j,k,w,p,t,g,q⟩ := (l.2 x _).mp e
      obtain ⟨rfl,rfl⟩ := op_inj q
      exact ⟨j,k,w,t,(cylinder_restriction g).mpr d⟩
  · constructor
    · rintro ⟨j,k,w,t⟩
      obtain ⟨s,g⟩ := pattern_exists w
      exact ⟨_,(l.2 x _).mpr ⟨j,k,w,s,t,g,rfl⟩⟩
    · rintro ⟨p,e⟩
      obtain ⟨j,k,w,_,t,_⟩ := (l.2 x p).mp e
      exact ⟨j,k,w,t⟩
  · constructor
    · intro f y hy
      obtain ⟨m,n,rfl,t,d⟩ := (children h _ _).mp hy
      exact f m (N.ext (show x.v = n.v from t) ▸ d)
    exact fun f y hy => f _ ((kid h y x).mpr hy)

theorem readout {C : Bitstream M} {G : M} (g : Borel G C) :
    ∃ bank, Readout G bank := by
  obtain ⟨L,B,l,e,b,s⟩ := uniform_code_bank C
  have labels : Labels (M:=M) L := ⟨l,fun x p => edge_iff.trans (e x p)⟩
  have graph : Graph G (power ωₘ) Tape := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨x,y,t,_⟩ := (g.1 _).mp hp
      exact ⟨_,_,power_spec.mpr x.sub,y.sub,op_spec.mpr t⟩
    · intro x hx
      obtain ⟨y,hy⟩ := g.2.1 ⟨_,power_spec.mp hx⟩
      exact ⟨_,edge_iff.mpr hy⟩
    · intro x y z h k
      obtain ⟨a,c,t,_⟩ := (g.1 _).mp (edge_iff.mp h)
      obtain ⟨_,d,u,_⟩ := (g.1 _).mp (edge_iff.mp k)
      obtain ⟨rfl,rfl⟩ := op_inj t
      obtain ⟨_,rfl⟩ := op_inj u
      exact g.2.2 a c d (edge_iff.mp h) (edge_iff.mp k)
  refine ⟨B,graph,⟨?_,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,R,t,rfl⟩ := (b z).mp hz
    exact ⟨_,_,i.ok,⟨_,_,_,_,node t labels⟩,op_spec.mpr rfl⟩
  · intro i hi
    obtain ⟨c,hc,_⟩ := s ⟨i,hi⟩
    exact ⟨_,edge_iff.mpr hc⟩
  · intro i c d h k
    obtain ⟨j,_,_,t⟩ := (b _).mp (edge_iff.mp h)
    obtain ⟨rfl,_⟩ := op_inj t
    obtain ⟨_,_,u⟩ := s j
    exact (u _ (edge_iff.mp h)).trans (u _ (edge_iff.mp k)).symm
  · intro x y i c h k
    obtain ⟨hx,hy⟩ := graph.typed h
    obtain ⟨j,R,t,q⟩ := (b _).mp (edge_iff.mp k)
    obtain ⟨rfl,rfl⟩ := op_inj q
    exact evaluate (a:=⟨x,power_spec.mp hx⟩) (b:=⟨y,hy⟩)
      t labels ((read_rel g.1).mp (edge_iff.mp h))

end InvariantsUniversality.Internal884.Bind
