import IU13BMountReverse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

theorem cancel_right (e : Elementary M X P j) (f : Elementary M A P F)
    (h : M.Map s A X) (eq : ∀ i, M.mem i A → M.app j (M.app s i) = M.app F i) :
    Elementary M A X s := by
  refine ⟨h,?_,?_⟩
  · intro i k ia ka z
    exact f.2.1 _ _ ia ka (by rw [←eq i ia,←eq k ka,z])
  intro n nw U V u v D E gen a b au bv ab
  obtain ⟨W,w⟩ := M.map_space n P
  obtain ⟨R,d,r⟩ := least_closed_factors u w v gen
  have g : ∀ K, Closed M n X P V W K → M.atPair K E R := by
    intro K c
    obtain ⟨L,l,z⟩ := reverse_family v w c
    exact z _ _ (r _ l)
  obtain ⟨_,p⟩ := M.cartesian n P
  have bm := (v _).mp bv
  obtain ⟨t,m,_,read⟩ := internal_compose_graph bm e.1 p
  have tw := (w _).mpr m
  have bt i (ni : M.mem i n) : M.app t i = M.app j (M.app b i) :=
    map_at m ((read _ _).mpr ⟨_,(bm.2 _ ni).2,(e.1.2 _ (bm.2 _ ni).1).2⟩)
  have at' i (ni : M.mem i n) : M.app t i = M.app F (M.app a i) := by
    rw [bt _ ni,ab _ ni,eq _ (((u _).mp au).2 _ ni).1]
  exact (f.2.2 _ nw _ _ u w _ _ d _ _ au tw at').trans
    (e.2.2 _ nw _ _ v w _ _ g _ _ bv tw bt).symm
end IU13B1.Neeman
