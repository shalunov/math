import IU11121FactorGround
/-! Internal maximality for set systems under inclusion. All chains,
including the least tower, are objects obtained by Separation. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}

def Line (V : ZFCModel.{0}) (c : V.obj) :=
  ∀ x y, V.mem x c → V.mem y c → V.sub x y ∨ V.sub y x

def Sup (V : ZFCModel.{0}) (c y : V.obj) :=
  ∀ x, V.mem x y ↔ ∃ z, V.mem z c ∧ V.mem x z

def Tower (V : ZFCModel.{0}) (a f t : V.obj) :=
  V.mem a t ∧ (∀ x y, V.mem x t → V.atPair f x y → V.mem y t) ∧
    ∀ c y, V.sub c t → Line V c → (∃ u, V.mem u c) → Sup V c y → V.mem y t

theorem sup_rule (V : ZFCModel.{0}) (c : V.obj) : Sup V c (V.sUnion c) := V.laws.union_spec _

theorem sup_le (h : Sup V c y) (sub : ∀ a, V.mem a c → V.sub a x) : V.sub y x := by
  intro z hz
  obtain ⟨a,ha,m⟩ := (h z).mp hz
  exact sub a ha z m

theorem le_sup (h : Sup V c y) (ma : V.mem a c) : V.sub a y :=
  fun z hz => (h z).mpr ⟨a,ma,hz⟩

theorem join_sub {z : V.obj} (l : V.sub x y) (m : V.sub y z) : V.sub x z :=
  fun w h => m w (l w h)

theorem connected (m : V.Map f g g) (up : ∀ w, V.mem w g → V.sub w (V.app f w))
    (lo : ∀ w, V.mem w g → V.sub a w) (tg : V.sub t g) (ht : Tower V a f t)
    (least : ∀ d, Tower V a f d → V.sub t d)
    (xt : V.mem x t) (comp : ∀ y, V.mem y t → V.sub y x → y ≠ x → V.sub (V.app f y) x) :
    ∀ y, V.mem y t → V.sub y x ∨ V.sub (V.app f x) y := by
  obtain ⟨B,q⟩ := V.cut t (push x (V.env (V.app f x)))
    (fun e => V.sub (e 0) (e 1) ∨ V.sub (e 2) (e 0)) (by sets16410)
  have read (z) : V.mem z B ↔ V.mem z t ∧ (V.sub z x ∨ V.sub (V.app f x) z) := q z
  have closed : Tower V a f B := by
    refine ⟨(read _).mpr ⟨ht.1,.inl (lo _ (tg _ xt))⟩,?_,?_⟩
    · intro y z hy e
      obtain ⟨yt,h⟩ := (read y).mp hy
      refine (read z).mpr ⟨ht.2.1 y z yt e,?_⟩
      have yz : V.sub y z := map_at m e ▸ up y (tg _ yt)
      rcases h with yx|fy
      · by_cases eq : y = x
        · subst y
          exact .inr (fun w hw => map_at m e ▸ hw)
        · exact .inl (map_at m e ▸ comp y yt yx eq)
      · exact .inr (join_sub (V := V) fy yz)
    · intro c y cb line ne sup
      have ct : V.sub c t := fun z h => ((read z).mp (cb _ h)).1
      refine (read _).mpr ⟨ht.2.2 _ _ ct line ne sup,?_⟩
      by_cases all : ∀ z, V.mem z c → V.sub z x
      · exact .inl (sup_le sup all)
      · obtain ⟨z,hz,no⟩ := not_forall.mp all |>.imp fun _ => not_imp.mp
        exact .inr (join_sub (V := V) (((read z).mp (cb _ hz)).2.resolve_left no) (le_sup sup hz))
  exact fun y hy => ((read y).mp (least B closed y hy)).2

end IU11121.ProductSpace
