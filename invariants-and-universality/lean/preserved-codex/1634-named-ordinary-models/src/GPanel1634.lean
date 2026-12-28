import EnlargeView1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

def Sheet (A R D S : ZFSet.{u}) := pair (pair A R) (pair D S)

theorem sheet_inj {R A' R' D' S' : ZFSet.{u}} (h : Sheet A R D S = Sheet A' R' D' S') :
    A = A' ∧ R = R' ∧ D = D' ∧ S = S' :=
  (raw_inj (show Raw ∅ A R D S = Raw ∅ A' R' D' S' from congrArg (pair ∅) h)).2

include B in
theorem sheet_form (P : Plain M a b c) (m : q ∈ P.locked.carrier) :
    ∃ A R D S, q = Sheet A R D S ∧ Form P ∅ A R D S := by
  obtain ⟨p,A,R,D,S,x,k⟩ := to_form P (P.last.pack (P.emptyLeft B) ⟨_,m⟩).property
  obtain ⟨rfl,j⟩ := pair_inj.mp (show pair ∅ q = pair p (Sheet A R D S) from x)
  exact ⟨_,_,_,_,j,k⟩

theorem at_sheet {R} (t : InThin M (Sheet A R D S) i z) : pair i z ∈ S := by
  obtain ⟨_,_,_,_,⟨_,_,u⟩,⟨_,_,w⟩,j⟩ := t
  obtain rfl := (pair_inj.mp u).2
  obtain rfl := (pair_inj.mp w).2
  exact j

structure GPanel (C : Comparison P O H) where
  A : ZFSet.{u}
  R : ZFSet.{u}
  D : ZFSet.{u}
  S : ZFSet.{u}
  d : ZFSet.{u}
  e : ZFSet.{u}
  r : ZFSet.{u}
  form : Form P ∅ A R D S
  view : GView C (Sheet A R D S) d e r
  points : ∀ i z, pair i z ∈ S → z ∈ d
  marked : Marked D d r

namespace GPanel
variable (T : GPanel C)

def base := Sheet T.A T.R T.D T.S
def code := GData T.base T.d T.e T.r

theorem valid : T.code ∈ C.graph.carrier := T.view.valid

include B s in
theorem image (m : Paint T.r i x z) : i ∈ T.D ∧ z ∈ T.d ∧ pair i z ∈ T.S := by
  have a := at_sheet ((T.view.admits B s m).paint).2.2.2.1
  exact ⟨(pair_mem_prod.mp (T.form.second.2.2.1 a)).1,T.points _ _ a,a⟩

include B v s in
theorem clear (m : Paint T.r i x z) (n : BlockedAt T.r i z) : False :=
  ((T.view.pair_rule B v.second.1 v.third.1 s.raw s.edges m n) _ _ rfl).1 rfl

include B v in
theorem stages : AtMost M omega T.D :=
  ⟨T.form.inner,(v.steps B).1.reduce B T.form.inner T.form.second.2.1⟩

include B v in
theorem size : AtMost M omega T.d :=
  ⟨T.view.dom,(v.steps B).1.reduce B T.view.dom T.view.graph.2.1⟩

end GPanel

include B v s in
theorem panel_dense (m : p ∈ C.graph.carrier) :
    ∃ T : GPanel C, pair T.code p ∈ C.graph.orderCode ∧ Part M true p T.base := by
  obtain ⟨q,d,e,r,rfl,h⟩ := graph_view C m
  obtain ⟨A,R,D,S,rfl,k⟩ := sheet_form B P h.base
  have l := (v.steps B).1
  obtain ⟨u,j⟩ := tier_points B l (v.bc B).2 (v.bc B).1 k.inner k.thin k.second
  have t : AtMost M omega d := ⟨h.dom,l.reduce B h.dom h.graph.2.1⟩
  have n := t.sum B u B.omega_square
  have f : d ∪ Points M b S ⊆ b := fun _ y => (mem_union.mp y).elim (fun i => h.graph.1 i)
    (fun i => (mem_sep.mp i).1)
  obtain ⟨g,gm,w,o⟩ := more_vertices B v h n f (fun _ i => mem_union.mpr (.inl i))
  have a := h.finish B v s w ⟨k.inner,l.reduce B k.inner k.second.2.1⟩ k.second.1 n.1 gm o
  exact ⟨⟨_,_,_,_,_,_,_,k,a,fun _ _ m => mem_union.mpr (.inr (j _ _ m)),mark_all B v f⟩,
    gdata_order B a h (P.locked.refl ⟨_,h.base⟩) o (fun _ i => mem_union.mpr (.inl i)),
    _,B.space.pairing (B.space.pairing h.dom h.edges) h.entries.1,rfl⟩
end IU1634.Internal
