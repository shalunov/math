import LoomCircuit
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

theorem together (w : Circuit V A L R f)
    (a : Settled V A L K t D F) (b : Settled V A L K t U H)
    (c : V.mem x D) (d : V.mem x U) : V.mem x F ↔ V.mem x H := by
  obtain ⟨B,v⟩ := V.cut D (push U (push F (V.env H))) (fun s =>
    V.mem (s 0) (s 1) ∧ ¬ (V.mem (s 0) (s 2) ↔ V.mem (s 0) (s 3))) (by int16410)
  change ∀ z, V.mem z B ↔ V.mem z D ∧ V.mem z U ∧ ¬ (V.mem z F ↔ V.mem z H) at v
  apply Classical.byContradiction
  intro n
  obtain ⟨i,m,l⟩ := bottom w (S := B) (fun _ z => a.1.1 _ ((v _).mp z).1) ((v x).mpr ⟨c,d,n⟩)
  obtain ⟨k,u,r⟩ := (v _).mp m
  apply r
  refine (a.2 i k).trans ((dark_congr ?_).trans (b.2 i u).symm)
  intro y h e
  exact Classical.byContradiction fun z =>
    l y h e ((v y).mpr ⟨a.1.2 _ _ k h e,b.1.2 _ _ u h e,z⟩)

theorem solved (w : Circuit V A L R f) (K t : V.obj) :
    ∃ H, Settled V A L K t A H ∧ ∀ x, V.mem x H ↔ V.mem x A ∧ Lit V A L K t x := by
  obtain ⟨H,h⟩ := V.cut A (push A (push L (push K (V.env t)))) (fun s =>
    Lit V (s 1) (s 2) (s 3) (s 4) (s 0)) (by apply dLit)
  change ∀ z, V.mem z H ↔ V.mem z A ∧ Lit V A L K t z at h
  obtain ⟨B,b⟩ := V.cut A (push A (push L (push K (V.env t)))) (fun s =>
    ∃ D F, Settled V (s 1) (s 2) (s 3) (s 4) D F ∧ V.mem (s 0) D)
    (by unfold Settled Downward Dark; int16410)
  change ∀ z, V.mem z B ↔ V.mem z A ∧ ∃ D F, Settled V A L K t D F ∧ V.mem z D at b
  have back {D F} (r : Settled V A L K t D F) {z} (k : V.mem z D) :
      V.mem z H ↔ V.mem z F := by
    rw [h,and_iff_right (r.1.1 _ k)]
    exact ⟨fun ⟨_,_,p,q,l⟩ => (together w p r q k).mp l,fun l => ⟨D,F,r,k,l⟩⟩
  have v : Settled V A L K t B H := by
    refine ⟨⟨fun _ k => ((b _).mp k).1,?_⟩,?_⟩
    · intro x y m i j
      obtain ⟨_,D,F,r,k⟩ := (b _).mp m
      exact (b _).mpr ⟨i,D,F,r,r.1.2 _ _ k i j⟩
    intro x m
    obtain ⟨_,D,F,r,k⟩ := (b _).mp m
    exact (back r k).trans ((r.2 _ k).trans (dark_congr fun _ i j =>
      (back r (r.1.2 _ _ k i j)).symm))
  have e : A = B := by
    apply V.laws.ext
    intro x
    refine ⟨?_,fun l => ((b _).mp l).1⟩
    intro p
    apply Classical.byContradiction
    intro n
    obtain ⟨S,s⟩ := V.cut A (V.env B) (fun u => ¬ V.mem (u 0) (u 1)) (by int16410)
    change ∀ z, V.mem z S ↔ V.mem z A ∧ ¬ V.mem z B at s
    obtain ⟨i,l,d⟩ := bottom w (S := S) (fun _ g => ((s _).mp g).1) ((s _).mpr ⟨p,n⟩)
    obtain ⟨i₀,i₁⟩ := (s i).mp l
    have prev (j) (m : V.mem j A) (e : V.atPair L i j) : V.mem j B :=
      Classical.byContradiction fun q => d j m e ((s _).mpr ⟨m,q⟩)
    obtain ⟨U,u⟩ := V.cut A (push B (V.env i)) (fun z =>
      V.mem (z 0) (z 1) ∨ z 0 = z 2) (by int16410)
    change ∀ z, V.mem z U ↔ V.mem z A ∧ (V.mem z B ∨ z = i) at u
    obtain ⟨F,q⟩ := V.cut U (push A (push L (push K (push t (V.env H)))))
      (fun z => Dark V (z 1) (z 2) (z 3) (z 4) (z 5) (z 0)) (by unfold Dark; int16410)
    change ∀ z, V.mem z F ↔ V.mem z U ∧ Dark V A L K t H z at q
    have down' (x) (m : V.mem x U) (y) (p : V.mem y A) (r : V.atPair L x y) : V.mem y B := by
      rcases ((u _).mp m).2 with z|rfl
      · exact v.1.2 _ _ z p r
      exact prev _ p r
    apply i₁
    refine (b i).mpr ⟨i₀,U,F,⟨⟨fun _ g => ((u _).mp g).1,fun x y a c j =>
      (u _).mpr ⟨c,.inl (down' x a y c j)⟩⟩,?_⟩,(u _).mpr ⟨i₀,.inr rfl⟩⟩
    intro z a
    rw [q,and_iff_right a]
    apply dark_congr
    intro y c j
    have k := down' z a y c j
    rw [q,and_iff_right ((u _).mpr ⟨c,.inl k⟩)]
    exact v.2 y k
  exact ⟨H,⟨⟨refl _,fun _ _ _ m _ => m⟩,fun _ m => v.2 _ (e ▸ m)⟩,h⟩

end IU13B2.Dyadic.InternalTree.Loom
