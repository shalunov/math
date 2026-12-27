import NoDecoder16410
import ModelGroup16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410
open ZFCModel
universe u
variable {M : ZFCModel.{u}} {k : M.obj}

/-- A code for noncommutation of a single group on a common label set. -/
def GraphLabel (M : ZFCModel.{u}) (k T C g : M.obj) :=
  ∃ f, M.Map f C k ∧
    ∀ x y, M.mem x C → M.mem y C →
    (M.atPair T (M.ev f x) (M.ev f y) ↔
      ¬ M.ev g (M.ordered x y) = M.ev g (M.ordered y x))

theorem graph_choice {H : GroupCode M} (u : M.AtMost H.carrier k) {Z}
    (z : M.Product k k Z) : ∃ T, M.mem T (M.power Z) ∧ GraphLabel M k T H.carrier H.mul := by
  obtain ⟨f,m,j⟩ := u
  obtain ⟨T,h⟩ := M.defineRel k k (fun a b => ∃ x y, M.mem x H.carrier ∧
    M.mem y H.carrier ∧ M.ev f x = a ∧ M.ev f y = b ∧
    ¬ M.ev H.mul (M.ordered x y) = M.ev H.mul (M.ordered y x)) (by ev16410)
  refine ⟨T,(M.laws.power_spec _ _).mpr (fun _ l => (z _).mpr (h.1 _ l)),f,m,?_⟩
  intro x y p q
  apply (h.2 _ _ (ev_mem m p) (ev_mem m q)).trans
  constructor
  · rintro ⟨v,w,mv,mw,r,s,t⟩
    have a := ev_inj m j mv p r
    have b := ev_inj m j mw q s
    subst v w; exact t
  exact fun t => ⟨x,y,p,q,rfl,rfl,t⟩

theorem choose_graphs {A : HostList M} (s : SmallList A k) :
    ∃ r Z, M.Map r A.index Z ∧ ∀ i, M.mem i A.index →
      GraphLabel M k (M.ev r i) (A.entry i).carrier (A.entry i).mul := by
  obtain ⟨f,Y,m,e⟩ := A.graph
  obtain ⟨Z,z⟩ := M.cartesian k k
  let P (i T) := ∃ C g v b, M.ev f i = M.ordered C b ∧ b=M.ordered g v ∧ GraphLabel M k T C g
  obtain ⟨R,d⟩ := M.defineRel A.index (M.power Z) P (by unfold P GraphLabel; ev16410)
  obtain ⟨r,q,l⟩ := select d fun i u => by
    obtain ⟨T,t,p⟩ := graph_choice (H := A.entry i) (s.2 i u) z
    exact ⟨T,t,_,_,_,_,(ev_map m u).trans (e i u),rfl,p⟩
  refine ⟨_,_,q,fun i u => ?_⟩
  rw [ev_map q u]
  obtain ⟨C,g,v,b,w,a,h⟩ := l i u
  rw [ev_map m u,e i u] at w
  obtain ⟨eq,eq'⟩ := ordered_inj (M := M) w
  have eg := (ordered_inj (M := M) (eq'.trans a)).1
  rw [eq,eg]; exact h

theorem group_ev {H : GroupCode M} (x y : Point H) :
    M.ev H.mul (M.ordered x.v y.v) = (x*y).v := by
  obtain ⟨D,h,m⟩ := H.binary
  exact ev_map m ((h _).mpr ⟨_,_,x.mem,y.mem,rfl⟩)

set_option maxHeartbeats 850000 in
theorem common_graph {A : HostList M} (hk : M.InfiniteCard k) (s : SmallList A k) :
    ∃ R, ∀ i, M.mem i A.index → ∃ f, M.Map f (A.entry i).carrier k ∧
      ∀ x y : Point (A.entry i),
        (M.atPair R (M.ev f x.v) (M.ev f y.v) ↔ x*y ≠ y*x) := by
  obtain ⟨r,_,_,h⟩ := choose_graphs s
  obtain ⟨D,d⟩ := M.cartesian A.index k
  obtain ⟨Z,z⟩ := M.cartesian k k
  obtain ⟨j,m,n⟩ := ZFCModel.trans (product_bound d z s.1 (M.refl_bound k)) (square hk z)
  obtain ⟨R,e⟩ := M.defineRel k k (fun u v => ∃ i a b, M.mem i A.index ∧ M.mem a k ∧ M.mem b k ∧
    M.ev j (M.ordered i a)=u ∧ M.ev j (M.ordered i b)=v ∧ M.atPair (M.ev r i) a b)
    (by ev16410)
  have label (i a) (l : M.mem i A.index) (v : M.mem a k) :=
    (d _).mpr ⟨i,a,l,v,rfl⟩
  refine ⟨R,fun i u => ?_⟩
  obtain ⟨f,t,w⟩ := h i u
  obtain ⟨g,b,o⟩ := M.func (A.entry i).carrier k (fun x => M.ev j (M.ordered i (M.ev f x)))
    (by ev16410) (fun x a => ev_mem m (label i _ u (ev_mem t a)))
  refine ⟨g,b,fun x y => ?_⟩
  apply (e.2 _ _ (ev_mem b x.mem) (ev_mem b y.mem)).trans
  have q : M.atPair (M.ev r i) (M.ev f x.v) (M.ev f y.v) ↔ x*y ≠ y*x := by
    rw [w _ _ x.mem y.mem,group_ev x y,group_ev y x]
    exact not_congr ⟨Point.ext,congrArg Point.v⟩
  apply Iff.trans _ q
  constructor
  · rintro ⟨l,a,c,v,p,q2,s1,s2,d⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M)
      (ev_inj m n (label _ _ v p) (label i _ u (ev_mem t x.mem)) (s1.trans (o _ x.mem)))
    have eq := (ordered_inj (M := M)
      (ev_inj m n (label _ _ v q2) (label _ _ v (ev_mem t y.mem)) (s2.trans (o _ y.mem)))).2
    exact eq ▸ d
  · exact fun p => ⟨_,_,_,u,ev_mem t x.mem,ev_mem t y.mem,(o _ x.mem).symm,(o _ y.mem).symm,p⟩
end IU16410
