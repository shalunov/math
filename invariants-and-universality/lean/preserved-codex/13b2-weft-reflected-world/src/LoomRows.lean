import LoomEvaluate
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

def RowTruth (V : ZFCModel.{0}) (A L K X : V.obj) :=
  V.Map X A (V.power (C V)) ∧ ∀ i, V.mem i A → ∀ t,
    V.mem t (V.app X i) ↔ V.mem t (C V) ∧ Lit V A L K t i

theorem truth_rows (V : ZFCModel.{0}) (A L K : V.obj) : ∃ X, RowTruth V A L K X := by
  obtain ⟨_,h⟩ := V.relate A (V.power (C V)) (push (C V) (push A (push L (V.env K))))
    (fun s => ∀ t, V.mem t (s 1) ↔ V.mem t (s 2) ∧ Lit V (s 3) (s 4) (s 5) t (s 0))
    (by repeat first | apply dLit | apply D.every | apply D.atom | apply D.iff | apply D.both)
  change V.Rel A _ _ (fun i B => ∀ t, V.mem t B ↔ V.mem t (C V) ∧ Lit V A L K t i) at h
  exact select h fun i _ => by
    obtain ⟨B,k⟩ := V.cut (C V) (push A (push L (push K (V.env i)))) (fun s =>
      Lit V (s 1) (s 2) (s 3) (s 0) (s 4)) (by apply dLit)
    exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ m => ((k _).mp m).1),k⟩

theorem sigma_children (w : Circuit V A L R f) (h : RowTruth V A L K X)
    (s : SigmaC V S)
    (u : ∀ j, V.mem j A → V.atPair L i j → V.mem (V.app X j) S) :
    ∃ B, V.mem B S ∧ ∀ t, V.mem t B ↔ ∃ j, V.mem j A ∧ V.atPair L i j ∧ V.mem t (V.app X j) := by
  obtain ⟨D,d⟩ := V.cut A (push L (V.env i)) (fun e => V.atPair (e 1) (e 2) (e 0)) (by int16410)
  change ∀ j, V.mem j D ↔ V.mem j A ∧ V.atPair L i j at d
  by_cases ne : ∃ j, V.mem j D
  · obtain ⟨g,k,r⟩ := onto_of_small (ZFCModel.trans (sub_bound (show V.sub D A from
      fun _ m => ((d _).mp m).1)) w.1) ne
    obtain ⟨_,l⟩ := V.relate V.omega (V.power (C V)) (push g (V.env X))
      (fun e => ∃ j, V.atPair (e 2) (e 0) j ∧ V.atPair (e 3) j (e 1)) (by int16410)
    change V.Rel V.omega (V.power (C V)) _ (fun n b => ∃ j, V.atPair g n j ∧ V.atPair X j b) at l
    obtain ⟨H,m,v⟩ := select l fun n b =>
      ⟨_,(h.1.2 _ ((d _).mp (k.2 _ b).1).1).1,_,(k.2 _ b).2,(h.1.2 _ ((d _).mp (k.2 _ b).1).1).2⟩
    have e (n) (i : V.mem n V.omega) : V.app H n = V.app X (V.app g n) := by
      obtain ⟨j,p,q⟩ := v n i
      rw [map_at k p,map_at h.1 q]
    obtain ⟨B,b⟩ := union_of m
    refine ⟨B,s.2.2.2.2 _ _ ⟨m,?_⟩ b,?_⟩
    · intro n j
      obtain ⟨l,r₀⟩ := (d _).mp (k.2 _ j).1
      rw [e _ j]
      exact u _ l r₀
    intro t
    rw [b]
    constructor
    · rintro ⟨n,y,z⟩
      obtain ⟨l,r₀⟩ := (d _).mp (k.2 _ y).1
      exact ⟨_,l,r₀,e _ y ▸ z⟩
    rintro ⟨j,y,z,q⟩
    obtain ⟨n,m₀,j₀⟩ := r _ ((d _).mpr ⟨y,z⟩)
    exact ⟨n,m₀,by rw [e _ m₀,j₀]; exact q⟩
  exact ⟨V.empty,s.2.1 _ ⟨fun _ m => (V.laws.empty_spec _ m).elim,fun _ m =>
    (V.laws.empty_spec _ m).elim⟩,fun _ => iff_of_false (V.laws.empty_spec _)
      (fun ⟨_,m,l,_⟩ => ne ⟨_,(d _).mpr ⟨m,l⟩⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
