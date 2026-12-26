import Scale16411

/-! First-order descriptions of the invariant entourage quotient. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace IU16411.Top
open IU16410 ZFCModel
universe u
variable {M : ZFCModel.{u}} {G : GroupCode M} {s u : M.obj}

def Half (M : ZFCModel.{u}) (m n V x y : M.obj) :=
  ∃ a b, M.atPair n x a ∧ Mult M m a y b ∧ M.mem b V
def Close (M : ZFCModel.{u}) (m n V x y : M.obj) :=
  Half M m n V x y ∧ Half M m n V y x
def Kernel (M : ZFCModel.{u}) (m n u x y : M.obj) :=
  ∀ i V, M.atPair u i V → Close M m n V x y

theorem half (V : M.obj) (x y : Pt G) : Half M G.mul G.inv V x.val y.val ↔
    M.mem (x⁻¹*y).val V := by
  constructor
  · rintro ⟨a,b,r,e,h⟩
    rw [← map_at G.unary r] at e
    rw [(mult G (G.unary.2 _ x.property).1 y.property).mp e] at h
    exact h
  · exact fun h => ⟨_,_,(G.unary.2 _ x.property).2,
      (mult G (G.unary.2 _ x.property).1 y.property).mpr rfl,h⟩

theorem close_iff (V : M.obj) (x y : Pt G) : Close M G.mul G.inv V x.val y.val ↔ Near V x y :=
  and_congr (half _ x y) (half _ y x)

def Same (u : M.obj) (x y : Pt G) := ∀ i, M.mem i M.omega → Near (M.app u i) x y

theorem Scale.kernel (h : Scale G s u) (x y : Pt G) :
    Kernel M G.mul G.inv u x.val y.val ↔ Same u x y := by
  constructor
  · exact fun e i hi => (close_iff _ x y).mp (e i _ (h.graph.2 i hi).2)
  · intro e i V p
    rw [← map_at h.graph p]
    exact (close_iff _ x y).mpr (e i (pair_domain h.graph p).1)

theorem Scale.classes (h : Scale G s u) :
    ∃ X q, M.sub X (M.power G.carrier) ∧ M.Map q G.carrier X ∧ M.Onto q G.carrier X ∧
      ∀ x y : Pt G, M.app q x.val = M.app q y.val ↔ Same u x y := by
  obtain ⟨r,hr⟩ := M.relate G.carrier (M.power G.carrier)
    (push G.carrier (push G.mul (push G.inv (M.env u))))
    (fun a => ∀ y, M.mem y (a 1) ↔ M.mem y (a 2) ∧ Kernel M (a 3) (a 4) (a 5) (a 0) y)
    (by unfold Kernel Close Half Mult; sets16410)
  change M.Rel G.carrier (M.power G.carrier) r
    (fun x V => ∀ y, M.mem y V ↔ M.mem y G.carrier ∧ Kernel M G.mul G.inv u x y) at hr
  have tot (x) (_ : M.mem x G.carrier) : ∃ V, M.mem V (M.power G.carrier) ∧
      ∀ y, M.mem y V ↔ M.mem y G.carrier ∧ Kernel M G.mul G.inv u x y := by
    obtain ⟨V,v⟩ := M.cut G.carrier (push G.mul (push G.inv (push u (M.env x))))
      (fun a => Kernel M (a 1) (a 2) (a 3) (a 4) (a 0))
      (by unfold Kernel Close Half Mult; sets16410)
    exact ⟨V,(M.laws.power_spec _ _).mpr (fun _ e => ((v _).mp e).1),v⟩
  obtain ⟨q,hq,l⟩ := ZFCModel.select hr tot
  obtain ⟨X,b⟩ := M.cut (M.power G.carrier) (M.env q)
    (fun a => ∃ x, M.atPair (a 1) x (a 0)) (by sets16410)
  change ∀ V, M.mem V X ↔ M.mem V (M.power G.carrier) ∧ ∃ x, M.atPair q x V at b
  refine ⟨X,q,fun _ e => ((b _).mp e).1,⟨hq.1,fun x hx =>
    ⟨(b _).mpr ⟨(hq.2 x hx).1,x,(hq.2 x hx).2⟩,(hq.2 x hx).2⟩⟩,?_,?_⟩
  · intro V v
    obtain ⟨x,p⟩ := ((b _).mp v).2
    exact ⟨x,(pair_domain hq p).1,map_at hq p⟩
  · have mem (x y : Pt G) : M.mem y.val (M.app q x.val) ↔ Same u x y :=
      (l x.val x.property y.val).trans ((and_iff_right y.property).trans (h.kernel x y))
    intro x y
    constructor
    · intro e
      apply (mem x y).mp
      rw [e]
      exact (mem _ _).mpr fun _ hi => h.refl hi y
    · intro e
      apply M.laws.ext
      intro z
      by_cases hz : M.mem z G.carrier
      · let w : Pt G := ⟨z,hz⟩
        exact (mem x w).trans (Iff.trans
          ⟨fun a i hi => h.tri hi (e _ (nextN hi)).symm (a _ (nextN hi)),
            fun a i hi => h.tri hi (e _ (nextN hi)) (a _ (nextN hi))⟩ (mem y w).symm)
      · rw [l _ x.property,l _ y.property]
        exact ⟨fun a => (hz a.1).elim,fun a => (hz a.1).elim⟩

structure Raw (G : GroupCode M) (u X m e n q : M.obj) : Prop where
  binary : ∃ D, M.Product X X D ∧ M.Map m D X
  unary : M.Map n X X
  graph : M.Map q G.carrier X
  onto : M.Onto q G.carrier X
  unit : M.app q G.id = e
  mul : ∀ x y : Pt G, M.app q (x*y).val = M.productAt m (M.app q x.val) (M.app q y.val)
  inv : ∀ x : Pt G, M.app q (x⁻¹).val = M.app n (M.app q x.val)
  ker : ∀ x y : Pt G, M.app q x.val = M.app q y.val ↔ Same u x y

variable {X m e n q : M.obj}
def valQ (q : M.obj) (x : Pt G) := M.app q x.val

theorem Raw.lift (r : Raw G u X m e n q) {a} (ha : M.mem a X) :
    ∃ x : Pt G, valQ q x = a := by
  obtain ⟨x,hx,t⟩ := r.onto _ ha
  exact ⟨⟨x,hx⟩,t⟩

def Raw.group (r : Raw G u X m e n q) : GroupCode M where
  carrier := X
  mul := m
  id := e
  inv := n
  unit_mem := r.unit ▸ (r.graph.2 _ G.unit_mem).1
  binary := r.binary
  unary := r.unary
  assoc := by
    intro a b c ha hb hc
    obtain ⟨x,rfl⟩ := r.lift ha
    obtain ⟨y,rfl⟩ := r.lift hb
    obtain ⟨z,rfl⟩ := r.lift hc
    unfold valQ
    rw [← r.mul,← r.mul,← r.mul,← r.mul,mul_assoc]
  unit_law := by
    intro a ha
    obtain ⟨x,rfl⟩ := r.lift ha
    have v : M.app q (1 : Pt G).val = e := r.unit
    unfold valQ
    rw [← v,← r.mul,← r.mul,one_mul,mul_one]
    exact ⟨rfl,rfl⟩
  inv_law := by
    intro a ha
    obtain ⟨x,rfl⟩ := r.lift ha
    unfold valQ
    rw [← r.inv,← r.mul,← r.mul,inv_mul_cancel,mul_inv_cancel]
    exact ⟨r.unit,r.unit⟩

theorem Raw.hom (r : Raw G u X m e n q) : Hom G r.group q :=
  ⟨r.graph,r.unit,fun x y hx hy => r.mul ⟨x,hx⟩ ⟨y,hy⟩⟩

end IU16411.Top
