import NearCongruence1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D : GroupCode M) {d f A x y : M.obj}

structure Representatives (d f A : M.obj) : Prop where
  sub : M.sub A D.carrier
  map : M.Map f D.carrier A
  fixed : ∀ x, M.mem x A → M.app f x = x
  near : ∀ x, M.mem x D.carrier → Near M d x (M.app f x)
  equal : ∀ x y, M.mem x D.carrier → M.mem y D.carrier →
    (M.app f x = M.app f y ↔ Near M d x y)

theorem representatives (g : PreGauge D d) : ∃ f A, Representatives D d f A := by
  obtain ⟨R,r⟩ := near_graph D d
  obtain ⟨L,l,_⟩ := M.wellorder D.carrier
  obtain ⟨T,t⟩ := M.relate D.carrier D.carrier (push R (M.env L))
    (fun s => M.atPair (s 2) (s 0) (s 1) ∧ ∀ y, M.atPair (s 2) (s 0) y →
      ¬M.atPair (s 3) y (s 1)) (by sets16410)
  change M.Rel D.carrier D.carrier T (fun x z => M.atPair R x z ∧
    ∀ y, M.atPair R x y → ¬M.atPair L y z) at t
  obtain ⟨f,m,p⟩ := ZFCModel.select t (fun x hx => by
    obtain ⟨B,b⟩ := M.cut D.carrier (push R (M.env x))
      (fun s => M.atPair (s 1) (s 2) (s 0)) (by sets16410)
    change ∀ y, M.mem y B ↔ M.mem y D.carrier ∧ M.atPair R x y at b
    obtain ⟨z,hz,e⟩ := l.least B (fun _ h => ((b _).mp h).1)
      ⟨x,(b _).mpr ⟨hx,(r.2 _ _ hx hx).mpr (Near.refl D g hx)⟩⟩
    exact ⟨z,((b _).mp hz).1,((b _).mp hz).2,fun _ h =>
      e _ ((b _).mpr ⟨((domain_rel r _ _).mp h).2.1,h⟩)⟩)
  have nf (x) (hx : M.mem x D.carrier) := (m.2 _ hx).1
  have c (x) (hx : M.mem x D.carrier) := (r.2 _ _ hx (nf _ hx)).mp (p _ hx).1
  have eq (x y) (hx : M.mem x D.carrier) (hy : M.mem y D.carrier) :
      M.app f x = M.app f y ↔ Near M d x y := by
    constructor
    · intro e
      have b := c x hx
      rw [e] at b
      exact Near.trans D g hx (nf _ hy) hy b (Near.symm D g hy (nf _ hy) (c _ hy))
    · intro a
      rcases l.trich _ _ (nf _ hx) (nf _ hy) with e|e|e
      · exact e
      · have u := Near.trans D g hy hx (nf _ hx) (Near.symm D g hx hy a) (c _ hx)
        exact ((p _ hy).2 _ ((r.2 _ _ hy (nf _ hx)).mpr u) e).elim
      · have u := Near.trans D g hx hy (nf _ hy) a (c _ hy)
        exact ((p _ hx).2 _ ((r.2 _ _ hx (nf _ hy)).mpr u) e).elim
  obtain ⟨A,h⟩ := M.cut D.carrier (M.env f)
    (fun s => M.atPair (s 1) (s 0) (s 0)) (by sets16410)
  change ∀ x, M.mem x A ↔ M.mem x D.carrier ∧ M.atPair f x x at h
  refine ⟨f,A,fun _ b => ((h _).mp b).1,⟨m.1,fun _ hx => ⟨?_,(m.2 _ hx).2⟩⟩,
    fun _ b => map_at m ((h _).mp b).2,c,eq⟩
  have a := nf _ hx
  have e := (eq _ _ hx a).mpr (c _ hx)
  have b := (m.2 _ a).2
  rw [← e] at b
  exact (h _).mpr ⟨a,b⟩

theorem Representatives.val (h : Representatives D d f A) (hx : M.mem x D.carrier) :
    M.mem (M.app f x) D.carrier := h.sub _ (h.map.2 _ hx).1

theorem Representatives.mul (h : Representatives D d f A) (g : PreGauge D d)
    (hx : M.mem x D.carrier) (hy : M.mem y D.carrier) :
    M.app f (D.prod x y) = M.app f (D.prod (M.app f x) (M.app f y)) :=
  (h.equal _ _ (product_mem D hx hy) (product_mem D (h.val D hx) (h.val D hy))).mpr
    (Near.mul D g hx (h.val D hx) hy (h.val D hy) (h.near _ hx) (h.near _ hy))

theorem Representatives.inv (h : Representatives D d f A) (g : PreGauge D d)
    (hx : M.mem x D.carrier) :
    M.app f (D.inverse x) = M.app f (D.inverse (M.app f x)) :=
  (h.equal _ _ (inverse_mem D hx) (inverse_mem D (h.val D hx))).mpr
    (Near.inv D g hx (h.val D hx) (h.near _ hx))

end IU1796.History
