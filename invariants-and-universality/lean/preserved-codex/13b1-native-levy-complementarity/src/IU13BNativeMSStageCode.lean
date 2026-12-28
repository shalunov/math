import IU13BNativeMSStageMount

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def DefLabelStage (M : ZFCModel.{0}) (k J A B i X Y p ν : M.obj) :=
  SupportStock M i k X ∧ SupportStock M A k Y ∧ SupportMap M p X Y ∧
  (∃ f, SupportMap M f A i ∧
    (∀ x y v, M.mem x A → M.mem y A → M.atPair f x v → M.atPair f y v → x = y) ∧
    (∀ v, M.mem v i → ∃ x, M.mem x A ∧ M.atPair f x v) ∧
    (∀ x y u v, M.mem x A → M.mem y A → M.atPair f x u → M.atPair f y v →
      (M.mem u v ↔ M.atPair B x y)) ∧
    ∀ t a, M.mem t X → M.atPair p t a → DefWordRead M A f t a) ∧
  ∃ μ, M.atPair J i μ ∧ ∀ D, M.mem D ν ↔ M.sub D Y ∧ LargePull M X μ p D

theorem label_stage_code_exact {k J A B i X Y p ν V : M.obj}
    (iw : M.mem i M.omega) (jm : M.Map J M.omega V)
    (fil : PowerFilter M X (M.app J i)) (scope : PowerScope M i k (M.app J i)) :
    DefLabelStage M k J A B i X Y p ν ↔
    SortedLabelStage M k J i A B X Y p ν ∧
      (∀ D, M.mem D ν ↔ M.sub D Y ∧ LargePull M X (M.app J i) p D) := by
  constructor
  · rintro ⟨x,y,pm,⟨f,sm,inj,onto,ord,read⟩,μ,μj,hμ⟩
    have fm := supportMap_iff.mp sm
    have mp := supportMap_iff.mp pm
    have x' t := (x t).trans supportMap_iff
    have y' t := (y t).trans supportMap_iff
    rw [←map_at jm μj] at hμ
    refine ⟨⟨⟨f,fm,?_,?_,?_,?_⟩,x',y',mp,?_⟩,hμ⟩
    · exact fun a b aa bb e => inj _ _ _ aa bb (e ▸ (fm.2 _ aa).2) (fm.2 _ bb).2
    · intro v vi
      obtain ⟨x,xa,fx⟩ := onto _ vi
      exact ⟨x,xa,map_at fm fx⟩
    · exact fun a b aa bb => ord _ _ _ _ aa bb (fm.2 _ aa).2 (fm.2 _ bb).2
    · exact fun t tx => (def_word_read_iff fm ((x' _).mp tx) ((y' _).mp (mp.2 _ tx).1)).mp
        (read _ _ tx (mp.2 _ tx).2)
    · intro D C dy ce
      rw [hμ,and_iff_right dy]
      constructor
      · intro c
        exact ⟨C,c,fun a ax => (ce a).trans (and_iff_right ax)⟩
      · rintro ⟨A',ha,rew⟩
        exact fil.2.2 _ _ ha (fun a aa => by
          have ax := (x' _).mpr (scope _ _ ha aa)
          exact (ce _).mpr ⟨ax,(rew _ ax).mp aa⟩) (fun a aa => ((ce a).mp aa).1)
  · rintro ⟨s,h⟩
    obtain ⟨f,fm,inj,onto,ord,read⟩ := s.sort
    refine ⟨fun t => (s.words t).trans supportMap_iff.symm,
      fun t => (s.labels t).trans supportMap_iff.symm,supportMap_iff.mpr s.labelMap,
      ⟨f,supportMap_iff.mpr fm,?_,?_,?_,?_⟩,_,(jm.2 _ iw).2,h⟩
    · exact fun x y v hx hy fx fy => inj _ _ hx hy ((map_at fm fx).trans (map_at fm fy).symm)
    · intro v vi
      obtain ⟨x,hx,e⟩ := onto _ vi
      exact ⟨x,hx,e ▸ (fm.2 _ hx).2⟩
    · intro x y u v hx hy fx fy
      rw [←map_at fm fx,←map_at fm fy]
      exact ord _ _ hx hy
    · intro t a tx pa
      rw [←map_at s.labelMap pa]
      exact (def_word_read_iff fm ((s.words _).mp tx) ((s.labels _).mp (s.labelMap.2 _ tx).1)).mpr
        (read _ tx)

def PackStage (M : ZFCModel.{0}) (k ω J A B z : M.obj) :=
  ∃ i X Y p ν y pν z', M.mem i ω ∧ pν = M.ordered p ν ∧ y = M.ordered Y pν ∧
    z' = M.ordered X y ∧ z = M.ordered i z' ∧ DefLabelStage M k J A B i X Y p ν

end IU13B1.Large
