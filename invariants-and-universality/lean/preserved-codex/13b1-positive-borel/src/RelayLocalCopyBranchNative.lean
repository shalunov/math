import RelayElementaryCopyPositionsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

/-- The graph of an individual extension. There is no fixed future path
or predetermined selection of the elementary chart at the next stage. -/
def CopyMove (M : ZFCModel.{0}) (O J t u : M.obj) :=
  ∃ i c j b f, t = M.ordered i c ∧ u = M.ordered j b ∧ M.atPair O i j ∧
    StageArrow M J i j f ∧
    ∀ x y z, M.atPair c x z → M.atPair f x y → M.atPair b y z

def LocalCopyLifts (M : ZFCModel.{0}) (L O J π Q : M.obj) :=
  ∀ i c, CopyPosition M L O J π Q i c →
    ∃ j b f, M.mem j M.omega ∧ M.atPair O i j ∧ StageArrow M J i j f ∧
      Elementary M (M.app L j) Q b ∧
      ∀ x, M.mem x (M.app L i) → M.app b (M.app f x) = M.app c x

/-- Only compatible charts belonging to D require successors.  D can
contain several competing charts at a stage, or none at a discarded stage. -/
def CopyStock (M : ZFCModel.{0}) (L O J π Q D : M.obj) :=
  M.atPair D M.empty π ∧
    ∀ i c, M.atPair D i c → CopyPosition M L O J π Q i c →
      ∃ j b f, M.atPair D j b ∧ M.mem j M.omega ∧ M.atPair O i j ∧ StageArrow M J i j f ∧
        Elementary M (M.app L j) Q b ∧
        ∀ x, M.mem x (M.app L i) → M.app b (M.app f x) = M.app c x

private theorem actual_copy_run {L O J π Q A U F W : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (lm : M.Map L M.omega U) (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (root : Elementary M (M.app L M.empty) Q π)
    (live : CopyStock M L O J π Q W) :
    ∃ D V Z, M.Map Z M.omega D ∧ M.app Z M.empty = M.ordered M.empty π ∧
      (∀ t, M.mem t D → ∃ i c, t = M.ordered i c ∧ M.mem c V ∧ CopyPosition M L O J π Q i c) ∧
      ∀ k, M.mem k M.omega → CopyMove M O J (M.app Z k) (M.app Z (M.succ k)) := by
  obtain ⟨D₀,V,dd,bound⟩ := actual_elementary_copy_positions (π := π) (Q := Q) orig lm bd
  obtain ⟨D,cut⟩ := M.cut D₀ (M.env W) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  change ∀ t, M.mem t D ↔ M.mem t D₀ ∧ M.mem t W at cut
  obtain ⟨R,rr⟩ := M.relate D D (push O (M.env J))
    (fun s => CopyMove M (s 2) (s 3) (s 0) (s 1)) (by unfold CopyMove StageArrow; sets16410)
  change M.Rel D D R (CopyMove M O J) at rr
  obtain ⟨G,gm,gr⟩ := select rr (by
    intro t td
    obtain ⟨i,c,rfl,p⟩ := (dd _).mp ((cut _).mp td).1
    obtain ⟨j,b,f,jb,jw,ij,ff,el,sq⟩ := live.2 _ _ ((cut _).mp td).2 p
    have next := actual_copy_next orig trans p jw ij ff el sq
    refine ⟨_,(cut _).mpr ⟨(dd _).mpr ⟨j,b,rfl,next⟩,jb⟩,i,c,j,b,f,rfl,rfl,ij,ff,?_⟩
    intro x y z xz xy
    have xx := (pair_domain p.2.2.1.1 xz).1
    have fe := orig.admissible _ _ _ p.1 jw (.inr ij) ff
    rw [← map_at fe.1 xy,← map_at p.2.2.1.1 xz,← sq _ xx]
    exact (el.1.2 _ (fe.1.2 _ xx).1).2)
  have base := (cut (M.ordered M.empty π)).mpr ⟨(dd _).mpr ⟨_,_,rfl,actual_copy_start orig root⟩,live.1⟩
  obtain ⟨Z,zm,run⟩ := M.iterate gm base
  refine ⟨D,V,Z,zm,map_at zm run.1,?_,?_⟩
  · intro t td
    obtain ⟨i,c,eq,p⟩ := (dd _).mp ((cut _).mp td).1
    exact ⟨i,c,eq,bound _ _ p,p⟩
  · intro k kw
    rw [M.run_eval gm zm run _ kw]
    exact gr _ (zm.2 _ kw).1

private theorem project_copy_run {L O J π Q D V Z : M.obj}
    (zm : M.Map Z M.omega D)
    (stock : ∀ t, M.mem t D → ∃ i c, t = M.ordered i c ∧ M.mem c V ∧ CopyPosition M L O J π Q i c) :
    ∃ P C, M.Map P M.omega M.omega ∧ M.Map C M.omega V ∧
      ∀ k, M.mem k M.omega → M.app Z k = M.ordered (M.app P k) (M.app C k) ∧
        CopyPosition M L O J π Q (M.app P k) (M.app C k) := by
  obtain ⟨R,r⟩ := M.relate M.omega M.omega (M.env Z)
    (fun s => ∃ t c, M.atPair (s 2) (s 0) t ∧ t = M.ordered (s 1) c) (by sets16410)
  change M.Rel M.omega M.omega R (fun k i => ∃ t c, M.atPair Z k t ∧ t = M.ordered i c) at r
  obtain ⟨P,pm,pr⟩ := select r (by
    intro k kw
    obtain ⟨i,c,eq,_,p⟩ := stock _ (zm.2 _ kw).1
    exact ⟨i,p.1,_,c,(zm.2 _ kw).2,eq⟩)
  obtain ⟨T,u⟩ := M.relate M.omega V (M.env Z)
    (fun s => ∃ t i, M.atPair (s 2) (s 0) t ∧ t = M.ordered i (s 1)) (by sets16410)
  change M.Rel M.omega V T (fun k c => ∃ t i, M.atPair Z k t ∧ t = M.ordered i c) at u
  obtain ⟨C,cm,cr⟩ := select u (by
    intro k kw
    obtain ⟨i,c,eq,cv,_⟩ := stock _ (zm.2 _ kw).1
    exact ⟨c,cv,_,i,(zm.2 _ kw).2,eq⟩)
  refine ⟨P,C,pm,cm,?_⟩
  intro k kw
  obtain ⟨i,c,eq,_,p⟩ := stock _ (zm.2 _ kw).1
  obtain ⟨t,b,kt,tb⟩ := pr _ kw
  obtain ⟨u,j,ku,uj⟩ := cr _ kw
  have a := (ordered_inj (M := M) (eq.symm.trans ((map_at zm kt).trans tb))).1
  have e := (ordered_inj (M := M) (eq.symm.trans ((map_at zm ku).trans uj))).2
  rw [← a,← e]
  exact ⟨eq,p⟩

private theorem actual_copy_path_trans {P O : M.obj}
    (pm : M.Map P M.omega M.omega)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (hop : ∀ k, M.mem k M.omega → M.atPair O (M.app P k) (M.app P (M.succ k))) :
    ∀ k l, M.mem l M.omega → M.mem k l → M.atPair O (M.app P k) (M.app P l) := by
  have all : ∀ l, M.mem l M.omega → ∀ k x y,
      M.mem k l → M.atPair P k x → M.atPair P l y → M.atPair O x y := by
    refine M.induct (push P (M.env O))
      (fun s => ∀ k x y, M.mem k (s 0) → M.atPair (s 1) k x →
        M.atPair (s 1) (s 0) y → M.atPair (s 2) x y) (by sets16410) ?_ ?_
    · exact fun _ _ _ h _ _ => (M.laws.empty_spec _ h).elim
    · intro l lw ih k x y kl kx ly
      change M.mem k (M.succ l) at kl
      change M.atPair P (M.succ l) y at ly
      change M.atPair P k x at kx
      change M.atPair O x y
      have step := hop _ lw
      rw [map_at pm ly] at step
      rcases (M.mem_succ _ _).mp kl with lt|rfl
      · exact trans _ _ _ (ih _ _ _ lt kx (pm.2 _ lw).2) step
      · rwa [← map_at pm kx]
  exact fun _ _ lw kl => all _ lw _ _ _ kl (pm.2 _ (M.omega_ord.1 _ lw _ kl)).2 (pm.2 _ lw).2

/-- Produce a full internal path and a roster of actual elementary maps
by choosing a single local lift at each position inside the model. -/
theorem actual_elementary_copy_path_on_stock {L O J π Q A U F W : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (lm : M.Map L M.omega U) (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (root : Elementary M (M.app L M.empty) Q π)
    (live : CopyStock M L O J π Q W) :
    ∃ P C V, M.Map P M.omega M.omega ∧ M.app P M.empty = M.empty ∧
      (∀ k l, M.mem l M.omega → M.mem k l → M.atPair O (M.app P k) (M.app P l)) ∧
      M.Map C M.omega V ∧
      (∀ k, M.mem k M.omega → Elementary M (M.app L (M.app P k)) Q (M.app C k)) ∧
      M.app C M.empty = π ∧ CopiedPathSquares M L J P C := by
  obtain ⟨D,V,Z,zm,z0,stock,run⟩ := actual_copy_run orig lm bd trans root live
  obtain ⟨P,C,pm,cm,read⟩ := project_copy_run zm stock
  have base := ordered_inj (M := M) ((read _ M.laws.infinity.1.1).1.symm.trans z0)
  have each k (kw : M.mem k M.omega) : M.atPair O (M.app P k) (M.app P (M.succ k)) ∧
      ∀ f x, StageArrow M J (M.app P k) (M.app P (M.succ k)) f →
        M.mem x (M.app L (M.app P k)) →
        M.app (M.app C (M.succ k)) (M.app f x) = M.app (M.app C k) x := by
    have sw := M.laws.infinity.1.2 _ kw
    obtain ⟨i,c,j,b,f,old,new,ij,ff,edge⟩ := run _ kw
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (old.symm.trans (read _ kw).1)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (new.symm.trans (read _ sw).1)
    refine ⟨ij,?_⟩
    intro g x gg xx
    obtain rfl := orig.unique _ _ _ _ ff gg
    have fe := orig.admissible _ _ _ (pm.2 _ kw).1 (pm.2 _ sw).1 (.inr ij) ff
    exact map_at (read _ sw).2.2.2.1.1 (edge _ _ _ ((read _ kw).2.2.2.1.1.2 _ xx).2
      (fe.1.2 _ xx).2)
  exact ⟨P,C,V,pm,base.1,actual_copy_path_trans pm trans (fun _ kw => (each _ kw).1),
    cm,fun _ kw => (read _ kw).2.2.2.1,base.2,fun _ kw => (each _ kw).2⟩

theorem actual_elementary_copy_path_from_lifts {L O J π Q A U F : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (lm : M.Map L M.omega U) (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (root : Elementary M (M.app L M.empty) Q π)
    (lift : LocalCopyLifts M L O J π Q) :
    ∃ P C V, M.Map P M.omega M.omega ∧ M.app P M.empty = M.empty ∧
      (∀ k l, M.mem l M.omega → M.mem k l → M.atPair O (M.app P k) (M.app P l)) ∧
      M.Map C M.omega V ∧
      (∀ k, M.mem k M.omega → Elementary M (M.app L (M.app P k)) Q (M.app C k)) ∧
      M.app C M.empty = π ∧ CopiedPathSquares M L J P C := by
  obtain ⟨D,V,dd,_⟩ := actual_elementary_copy_positions (π := π) (Q := Q) orig lm bd
  refine actual_elementary_copy_path_on_stock (W := D) orig lm bd trans root ⟨?_,?_⟩
  · exact (dd _).mpr ⟨_,_,rfl,actual_copy_start orig root⟩
  · intro i c _ p
    obtain ⟨j,b,f,jw,ij,ff,el,sq⟩ := lift _ _ p
    exact ⟨j,b,f,(dd _).mpr ⟨j,b,rfl,actual_copy_next orig trans p jw ij ff el sq⟩,jw,ij,ff,el,sq⟩

end IU13B2.Dyadic.InternalTree.Loom
