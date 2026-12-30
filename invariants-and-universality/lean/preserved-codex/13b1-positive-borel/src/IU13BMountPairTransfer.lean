import IU13BMountClip
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

variable {f b : M.obj}
namespace Plane
variable (m : Plane M Q κ Λ E F H T R P G)
include m

theorem same_clip (o : OrderProjection M κ Λ F H) (dec : Decoder M Q κ Λ E F l r)
    (pr : M.Product κ κ I) (u : Entry M Q κ Λ E f a) (v : Entry M Q κ Λ E g a)
    (mf : M.Map f D Q) (atRow : ∀ i, M.mem i D → meet M I (M.app f i) (M.app g i))
    (s : PairSet M Λ (ev M G f a)) : ev M G g a = ev M G f a := by
  have test h z (hz : Entry M Q κ Λ E h z) :
      ∃ i, M.mem i κ ∧ (M.mem (ev M G h z) (ev M G g a) ↔
        M.mem (M.app h i) I ∧ M.mem (ev M G h z) (ev M G f a)) := by
    have w := triple_in hz.2.1 u.2.1 u.2.1
    have both := m.cube.meet w (m.atomic w 0 1 hz u false) (m.atomic w 0 1 hz v false)
    obtain ⟨t,k,ok,b,c⟩ := m.cube.realize (m.cube.meet w (m.cube.valid w 1 u) both) w
    exact ⟨t 0,k 0,c.trans ((atRow _ (pair_domain mf ok).1 _).trans (and_congr_right fun _ => b.symm))⟩
  apply M.laws.ext
  intro x
  constructor
  · intro xg
    obtain ⟨h,z,e,rfl⟩ := m.term (m.trans _ (m.at_term v) _ xg)
    obtain ⟨_,_,w⟩ := test h z e
    exact (w.mp xg).2
  intro xf
  obtain ⟨i,j,y,z,rfl⟩ := s _ xf
  obtain ⟨h,t,e,eq,rows⟩ := m.pair_seed o dec y z
  rw [←eq] at xf ⊢
  obtain ⟨k,kk,w⟩ := test _ _ e
  exact w.mpr ⟨(pr _).mpr (rows k kk),xf⟩

theorem low_pairs (o : OrderProjection M κ Λ F H) (dec : Decoder M Q κ Λ E F l r)
    (captures : ∀ y, M.mem y Q → PairSet M κ y → M.mem y L)
    (xp : M.mem x P) (xs : PairSet M Λ x) :
    ∃ t, ShortRepresentative M κ L Q E Λ t ∧ M.app G t = x := by
  obtain ⟨f,a,u,rfl⟩ := m.term xp
  obtain ⟨D,A,p,e,b⟩ := u.2.2
  have mf := p.2.map
  have dq := m.loc.domain m.bounds u.1 m.crit mf p.1
  obtain ⟨I,iq,pr⟩ := m.loc.square m.crit
  obtain ⟨g,gq,mg,clip⟩ := m.loc.clip dq iq u.1 mf
  have v : Entry M Q κ Λ E g a := ⟨gq,u.2.1,D,A,⟨p.1,LevyGraph.of_map mg⟩,e,b⟩
  have lg : M.Map g D L := by
    refine ⟨mg.1,fun i di => ⟨captures _ (mg.2 _ di).1 ?_,(mg.2 _ di).2⟩⟩
    exact fun z j => (pr _).mp ((clip _ di _).mp j).1
  exact ⟨_,⟨_,_,D,A,gq,u.2.1,⟨p.1,LevyGraph.of_map lg⟩,e,b,rfl⟩,
    m.same_clip o dec pr u v mf clip xs⟩
end Plane
end IU13B1.Neeman
