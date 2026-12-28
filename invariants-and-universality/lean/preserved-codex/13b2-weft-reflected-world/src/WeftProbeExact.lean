import LoomProbe
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

theorem projected (a : Valid V p) (e : Inclusion V E) :
    ∃ X, Count E X ∧ E.sub X (C E) ∧ E.Map (e.j p) X (C E) := by
  obtain ⟨X,⟨v,m,h⟩,s,w⟩ := asMap a
  have a₀ := lift_map e m
  have i := lift_power_map e w
  rw [e.natural] at a₀ i
  refine ⟨_,⟨_,a₀,lift_inj e m h⟩,?_,i⟩
  intro y u
  obtain ⟨_,q,rfl⟩ := (e.members _ _).mp u
  exact old_real e (s _ q)

theorem prefix_iff (h : Numbering V B f) (a : V.sub s B)
    (w : Captures V f r t) :
    (∀ n, V.mem n V.omega → (∃ z, V.mem z s ∧ V.atPair f z n) → V.mem n t) ↔ V.sub s r := by
  constructor
  · intro k z b
    obtain ⟨l,i⟩ := h.2.1.2 _ (a _ b)
    exact (w _).mpr ⟨_,i,k _ l ⟨z,b,i⟩⟩
  rintro k n _ ⟨z,b,j⟩
  obtain ⟨_,l,u⟩ := (w _).mp (k _ b)
  exact ((map_at h.2.1 l).symm.trans (map_at h.2.1 j)) ▸ u

theorem exact_probe (h : Numbering V B f) (a : V.sub s B) (m : V.Map p X (C V))
    (u : V.sub X (C V)) (c : V.sub H X) (w : Captures V f r t)
    (d : RealizedSeries V F r g K) (l : V.sub p g → V.sub p F) :
    Probe V V.omega (C V) f p s H t ↔ TripleTest V r g p s H := by
  unfold Probe
  rw [prefix_iff h a w]
  constructor
  · rintro ⟨b,v⟩
    have sub : V.sub p g := by
      intro z k
      obtain ⟨x,i,rfl⟩ := m.1 _ k
      obtain ⟨j,o,y⟩ := ((pass_iff w).mp (v _ _ k)).1
      have eq := limit_at d.1 d.2.1 (u _ i) (m.2 _ i).1 o y
      exact eq ▸ (d.2.1.1.2 _ (u _ i)).2
    refine ⟨sub,b,fun _ i => i,?_⟩
    intro x i
    obtain ⟨y,z⟩ := m.2 _ (c _ i)
    exact ⟨_,y,sub _ z,((pass_iff w).mp (v _ _ z)).2 i⟩
  rintro ⟨b,j,_,v⟩
  refine ⟨j,fun x y i => (pass_iff w).mpr ⟨(d.2.2.2 _ _ (l b _ i)).2,?_⟩⟩
  intro o
  obtain ⟨_,_,z,t₀⟩ := v x o
  exact ((map_at d.2.1.1 z).symm.trans (map_at d.2.1.1 (b _ i))) ▸ t₀

end IU13B2.Dyadic.InternalTree.Loom
