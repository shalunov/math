import B2InsidePush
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

variable {A : V.obj} {N : SharpTruthFrame V U A}

def parserOn (N : SharpTruthFrame V U A) (D : V.obj) :=
  sharpLiteralSyntax V D N.C N.EL N.ER N.ML N.MR N.Mk N.Fl N.Fr N.Bdy

theorem parserOn.bound {D c : V.obj} (s : parserOn N D) (m : V.mem c N.C) :
    ∃ R n, SharpFrameMatch V N N R n ∧ V.atPair R c c := by
  obtain ⟨p,o,el,er,ml,mr,ma,fl,fr,fd⟩ := s
  obtain ⟨e,k,i,a,b,u,rfl,d,g⟩ := (o c).mp m
  obtain ⟨C,n,t,w,_,read⟩ := sharp_rooted_literal_reads p a b g d u
  let Z := V.ordered e k
  obtain ⟨R,h⟩ := V.relate N.C N.C (push C (V.env Z))
    (fun s => s 0 = s 1 ∧ ∃ j, V.mem j (s 2) ∧ s 0 = V.ordered (s 3) j)
    (by int16410)
  change V.Rel N.C N.C R (fun x y => x = y ∧ ∃ j, V.mem j C ∧ x = V.ordered Z j) at h
  have rr (x y) (l : V.atPair R x y) :=
    (h.2 x y (sharp_rel_bound h _ _ l).1 (sharp_rel_bound h _ _ l).2).mp l
  have ed (F x y) (l : V.atPair R x y) (z) : V.atPair F x z ↔ V.atPair F y z := by
    rw [(rr x y l).1]
  have bd {L v x} (r : V.Rel N.C V.omega L (sharpRootRead V v))
      (l : V.atPair R x x) (z) (q : V.atPair L x z) : V.mem z n := by
    obtain ⟨_,j,mj,rfl⟩ := rr _ _ l
    obtain ⟨e',k',i',_,rfl,eq,val⟩ := (r.2 _ _ (sharp_rel_bound h _ _ l).1
      (by obtain ⟨c,y,r',s',eq'⟩ := r.1 _ q; exact (ordered_inj (M := V) eq').2.symm ▸ s')).mp q
    obtain ⟨ee,rfl⟩ := ordered_inj (M := V) eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (x := e) (y := k) ee
    exact (read _ _ _ mj val).2.1
  have ch {L v} (r : V.Rel N.C N.C L (sharpChildRead V v)) (vv : V.mem v (sharpChildrenTags V)) :
      sharpCodeChildMatch V R N.C N.C L L := by
    have step (x y) (l : V.atPair R x x) (q : V.atPair L x y) : V.atPair R y y := by
      obtain ⟨_,j,mj,rfl⟩ := rr _ _ l
      obtain ⟨mx,my⟩ := sharp_rel_bound r _ _ q
      obtain ⟨e',k',i',u',_,rfl,eq,rfl,val⟩ := (r.2 _ _ mx my).mp q
      obtain ⟨ee,rfl⟩ := ordered_inj (M := V) eq
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (x := e) (y := k) ee
      exact (h.2 _ _ my my).mpr ⟨rfl,u',(read _ _ _ mj val).2.2 vv,rfl⟩
    constructor <;> intro x y z l q <;> obtain rfl := (rr _ _ l).1 <;>
      exact ⟨z,(sharp_rel_bound r _ _ q).2,q,step _ _ l q⟩
  have ts := sharp_child_tags V
  refine ⟨R,n,⟨w,ed _,ed _,ed _,ed _,ed _,?_,ch fl ts.1,ch fr ts.2.1,ch fd ts.2.2⟩,
    (h.2 _ _ m m).mpr ⟨rfl,i,t,rfl⟩⟩
  intro x y l z q
  obtain rfl := (rr _ _ l).1
  exact q.elim (bd el l z) (fun r => r.elim (bd er l z) (fun r =>
    r.elim (bd ml l z) (fun r => r.elim (bd mr l z) (bd ma l z))))

end IU13B2.Dyadic.InternalTree.Loom
