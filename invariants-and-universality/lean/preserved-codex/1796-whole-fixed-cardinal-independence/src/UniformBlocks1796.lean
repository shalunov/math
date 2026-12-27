import BlockRelations1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {T U P W d b x y z w a c : M.obj} {G D : GroupCode M}

theorem group_product {H : GroupCode M} {a b : M.obj}
    (h : M.mem a H.carrier) (k : M.mem b H.carrier) : M.mem (H.prod a b) H.carrier := by
  obtain ⟨_,p,m⟩ := H.binary
  exact (m.2 _ (prod_hit p h k)).1

theorem block_triangle (l : Blocks M T U P W) (g : PowerAlgebra G D W)
    (db : DoubleRoom M d b) (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (hz : M.mem z D.carrier) (u : NearRows M T U b x y) (v : NearRows M T U b y z) :
    NearRows M T U d x z := by
  apply combine_rows l db u v
  intro n a k h e f
  exact (agree_at (g.map _ hx) (g.map _ hz) h).mpr
    (((agree_at (g.map _ hx) (g.map _ hy) h).mp e).trans
      ((agree_at (g.map _ hy) (g.map _ hz) h).mp f))

theorem block_product (l : Blocks M T U P W) (g : PowerAlgebra G D W)
    (db : DoubleRoom M d b) (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (hz : M.mem z D.carrier) (hw : M.mem w D.carrier)
    (u : NearRows M T U b x y) (v : NearRows M T U b z w) :
    NearRows M T U d (D.prod x z) (D.prod y w) := by
  apply combine_rows l db u v
  intro n a k h e f
  apply (agree_at (g.map _ (group_product (H := D) hx hz))
    (g.map _ (group_product (H := D) hy hw)) h).mpr
  rw [g.mul _ _ hx hz _ h,g.mul _ _ hy hw _ h,
    (agree_at (g.map _ hx) (g.map _ hy) h).mp e,(agree_at (g.map _ hz) (g.map _ hw) h).mp f]

theorem block_inverse (l : Blocks M T U P W) (g : PowerAlgebra G D W)
    (db : DoubleRoom M d b) (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (u : NearRows M T U b x y) : NearRows M T U d (D.inverse x) (D.inverse y) := by
  apply combine_rows l db u u
  intro n a k h e _
  apply (agree_at (g.map _ (D.unary.2 _ hx).1) (g.map _ (D.unary.2 _ hy).1) h).mpr
  change M.app (D.inverse x) _ = M.app (D.inverse y) _
  rw [g.inv _ hx _ h,g.inv _ hy _ h,(agree_at (g.map _ hx) (g.map _ hy) h).mp e]

def RowOpen (M : ZFCModel.{0}) (A T U t : M.obj) :=
  ∀ V, M.mem V t ↔ M.sub V A ∧ ∀ x, M.mem x V → ∃ d, M.mem d M.omega ∧
    ∀ y, M.mem y A → NearRows M T U d x y → M.mem y V

theorem open_rows (M : ZFCModel.{0}) (A T U : M.obj) : ∃ t, RowOpen M A T U t := by
  obtain ⟨t,v⟩ := M.cut (M.power A) (push A (push M.omega (push M.K (push T (M.env U)))))
    (fun s => ∀ x, M.mem x (s 0) → ∃ d, M.mem d (s 2) ∧
      ∀ y, M.mem y (s 1) → Close M (s 2) (s 3) (s 4) (s 5) d x y → M.mem y (s 0))
    (by repeat first | apply dClose | apply D.atom | apply D.imp | apply D.some |
          apply D.both | apply D.every)
  exact ⟨t,fun V => (v _).trans (and_congr_left fun _ => M.laws.power_spec _ _)⟩

end IU1796.Lower
