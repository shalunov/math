import IU11121RecursiveJoint
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ i₁ t₁ A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ i₂ t₂ A₂ B₂ C₂ x₂ y₂ v₂ : W'.obj}
variable {z₁ : W.obj} {z₂ : W'.obj}
variable {b₁ μ₁ p₁ d₁ ρ₁ r₁ T₁ U₁ s₁ f₁ e₁ : W.obj}
         {b₂ μ₂ p₂ d₂ ρ₂ r₂ T₂ s₂ f₂ e₂ : W'.obj}

def Catalog {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) (Q T : V.obj) :=
  (∃ J X, ProdSet V.toSets (V.power k) J X ∧ V.sub T X) ∧
  ∀ L z, V.atPair T L z ↔ V.sub L k ∧ V.AtMost L V.omega ∧
    ∃ q f s, z = V.ordered q f ∧ V.Map q V.omega Q ∧ V.Onto q V.omega Q ∧
      V.Map f V.omega R.events ∧ ProdSet V.toSets L V.omega s ∧
      ∀ n, V.mem n V.omega → Extension.Controls V R.space (V.app f n) s

theorem catalog (R : RandomOver V W k) (Q : V.obj) : ∃ T, Catalog R Q T := by
  obtain ⟨Y,hY⟩ := V.map_space V.omega Q
  obtain ⟨Z,hZ⟩ := V.map_space V.omega R.events
  obtain ⟨J,hJ⟩ := V.cartesian Y Z
  obtain ⟨T,hT⟩ := V.relate (V.power k) J (push V.omega (push Q (V.env R.space)))
    (fun z => V.AtMost (z 0) (z 2) ∧ ∃ q f s, z 1 = V.ordered q f ∧
      (∀ y, V.mem y (z 3) → ∃ n, V.mem n (z 2) ∧ V.atPair q n y) ∧
      ProdSet V.toSets (z 0) (z 2) s ∧
      ∀ n a, V.mem n (z 2) → V.atPair f n a → Extension.Controls V (z 4) a s)
    (by unfold ProdSet Extension.Controls; sets16410)
  obtain ⟨X,hX⟩ := V.cartesian (V.power k) J
  refine ⟨T,⟨J,X,hX,fun _ m => (hX _).mpr (hT.1 _ m)⟩,?_⟩
  intro L z
  rw [rel_all hT,V.laws.power_spec]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨m,small,q,f,s,rfl,onto,pr,h⟩
    obtain ⟨mq,mf⟩ := (prod_mem (V := V) hJ).mp m
    have qmap := (hY _).mp mq
    have fmap := (hZ _).mp mf
    refine ⟨small,q,f,s,rfl,qmap,?_,fmap,pr,fun n hn => h n _ hn (fmap.2 _ hn).2⟩
    intro y hy
    obtain ⟨n,hn,e⟩ := onto y hy
    exact ⟨n,hn,map_at qmap e⟩
  rintro ⟨small,q,f,s,rfl,mq,onto,mf,pr,h⟩
  refine ⟨(prod_mem (V := V) hJ).mpr ⟨(hY _).mpr mq,(hZ _).mpr mf⟩,
    small,q,f,s,rfl,?_,pr,?_⟩
  · intro y hy
    obtain ⟨n,hn,rfl⟩ := onto _ hy
    exact ⟨_,hn,(mq.2 _ hn).2⟩
  intro n a hn e
  obtain rfl := map_at mf e
  exact h n hn

def EvaluatesName (W : ZFCModel.{0}) (T G w x L : W.obj) :=
  ∃ z q f, W.atPair T L z ∧ z = W.ordered q f ∧
    ∀ n y a, W.mem n w → W.atPair q n y → W.atPair f n a →
      (W.mem y x ↔ W.mem a G)

theorem named_real (all : CodeSupport R) (sq : ProdSet V.toSets V.omega V.omega Q)
    (ct : Catalog R Q T) (cx : Cut W.toSets x₁) :
    ∃ L, W.mem L (R.old (V.power k)) ∧ EvaluatesName W (R.old T) R.G W.omega x₁ L := by
  have zero := V.laws.infinity.1.1
  obtain ⟨s,sj,sm,_,q,f,mq,oq,mf,val⟩ := all Q (V.omega_square sq)
    ⟨_,(prod_mem sq).mpr ⟨zero,zero⟩⟩ _ (cut_base (R := R) sq cx)
  obtain ⟨L,lk,lm,bound⟩ := rows R sj sm
  obtain ⟨u,hu⟩ := V.cartesian L V.omega
  have edge : V.atPair T L (V.ordered q f) := (ct.2 _ _).mpr ⟨lk,lm,q,f,u,rfl,mq,oq,mf,hu,
    fun n hn i j hi hj e => (val _ hn).1 _ _ hi hj (fun z y h => e _ _ (bound _ hu _ h))⟩
  refine ⟨_,(lift_mem R _ _).mpr ((V.laws.power_spec _ _).mpr lk),_,_,_,
    (lift_edge R _ _ _).mpr edge,lift_ordered R _ _,?_⟩
  intro n y a hn ny na
  obtain ⟨m,hm,rfl⟩ := nat_old R hn
  have yv := (map_at (lift_map R mq).1 ny).symm.trans ((lift_map R mq).2 _ hm)
  have av := (map_at (lift_map R mf).1 na).symm.trans ((lift_map R mf).2 _ hm)
  rw [yv,av]
  exact (val _ hm).2

end
end IU11121.Spectra.Recursive
