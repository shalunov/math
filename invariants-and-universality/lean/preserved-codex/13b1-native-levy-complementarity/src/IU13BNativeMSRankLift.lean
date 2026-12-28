import IU13BNativeMSOrdinalIdentity

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
open IU13B.ModelBT.Wadge.Projective
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
variable {k B U α : M.obj}

theorem small_extension_preserves_support_ordinal_ultrapower
    (hk : M.Ordinal k) (hω : M.mem M.omega k) (ord : M.Ordinal α)
    (small : Small M k A.carrier) (fil : PowerFilter M B U)
    (dec : PowerDecision M B U) (complete : CompleteOn M k U)
    (scope : ∀ X, M.mem X U → M.sub X B) :
    ∃ F T L ν F' L', (∀ f, M.mem f F ↔ M.Map f B α) ∧ M.Ordinal T ∧
      M.Map L F T ∧ M.Onto L F T ∧
      (∀ D, (extension A g).mem D ν ↔ (extension A g).sub D (check A g B) ∧
        ∃ Y, M.mem Y U ∧ (extension A g).sub (check A g Y) D) ∧
      (∀ f, (extension A g).mem f F' ↔
        (extension A g).Map f (check A g B) (check A g α)) ∧
      (extension A g).Map L' F' (check A g T) ∧ (extension A g).Onto L' F' (check A g T) ∧
      (∀ f, M.mem f F → (extension A g).app L' (check A g f) = check A g (M.app L f)) ∧
      (∀ f g', (extension A g).mem f F' → (extension A g).mem g' F' →
        ((extension A g).mem ((extension A g).app L' f) ((extension A g).app L' g') ↔
          MeasureLess (extension A g) ν f g')) := by
  let E := extension A g
  let e : Inclusion M E := ⟨check A g,fun _ _ h => check_injective A g h,old_members A g⟩
  obtain ⟨F,T,L,Fsh,To,Lm,Lo,Llt,Leq⟩ := support_ordinal_ultrapower hk hω ord fil dec complete scope
  obtain ⟨ν,νf,νd,νc,νspec⟩ := small_extension_support_measure A g hk hω small fil dec complete scope
  have νscope D (d : E.mem D ν) := ((νspec D).mp d).1
  have eh : E.mem E.omega (e.j k) := by
    rw [←e.natural]
    exact (e.mem _ _).mpr hω
  obtain ⟨K,W,L',Ksh,Wo,Lm',Lo',Llt',Leq'⟩ :=
    support_ordinal_ultrapower (ord_image e hk) eh (ord_image e ord) νf νd νc νscope
  have image f (fF : M.mem f F) : E.mem (e.j f) K :=
    (Ksh _).mpr (map_image e ((Fsh _).mp fF))
  have less f h (ff : M.mem f F) (hh : M.mem h F) :
      E.mem (E.app L' (e.j f)) (E.app L' (e.j h)) ↔ M.mem (M.app L f) (M.app L h) :=
    (Llt' _ _ (image _ ff) (image _ hh)).trans
      ((support_lift_comparison e scope νspec ((Fsh _).mp ff) ((Fsh _).mp hh) (fun x y => (e.mem x y).symm)).symm.trans
        (Llt _ _ ff hh).symm)
  have equal f h (ff : M.mem f F) (hh : M.mem h F) :
      E.app L' (e.j f) = E.app L' (e.j h) ↔ M.app L f = M.app L h :=
    (Leq' _ _ (image _ ff) (image _ hh)).trans
      ((support_lift_comparison e scope νspec ((Fsh _).mp ff) ((Fsh _).mp hh)
        (fun u v => ⟨congrArg e.j,e.inj _ _⟩)).symm.trans (Leq _ _ ff hh).symm)
  have reps a (aK : E.mem a K) : ∃ f, M.mem f F ∧ E.app L' a = E.app L' (e.j f) := by
    obtain ⟨f,Z,fm,hZ,agree⟩ := small_extension_ground_supported_function A g fil dec complete scope small a
      ((Ksh _).mp aK)
    have fF := (Fsh _).mpr fm
    refine ⟨f,fF,(Leq' _ _ aK (image _ fF)).mpr ?_⟩
    have sub : E.sub (e.j Z) (e.j B) := by
      intro x xz
      obtain ⟨y,yz,rfl⟩ := (e.members _ _).mp xz
      exact (e.mem _ _).mpr (scope _ hZ _ yz)
    refine ⟨e.j Z,(νspec _).mpr ⟨sub,Z,hZ,fun _ h => h⟩,fun x xz => ?_⟩
    obtain ⟨y,yz,rfl⟩ := (e.members _ _).mp xz
    rw [checked_map_value e fm (scope _ hZ _ yz)]
    exact agree _ yz
  obtain ⟨H,s⟩ := E.relate (e.j T) W (push (e.j F) (push (e.j L) (E.env L')))
    (fun q => ∃ a, E.mem a (q 2) ∧ E.atPair (q 3) a (q 0) ∧ E.atPair (q 4) a (q 1))
    (by sets16410)
  change E.Rel (e.j T) W H (fun x y => ∃ a, E.mem a (e.j F) ∧
    E.atPair (e.j L) a x ∧ E.atPair L' a y) at s
  obtain ⟨hm,hq⟩ := s.map (by
    intro x xT
    obtain ⟨b,bT,rfl⟩ := (e.members _ _).mp xT
    obtain ⟨f,fF,eq⟩ := Lo _ bT
    have jL : E.atPair (e.j L) (e.j f) (e.j b) := (e.graph _ _ _).mpr (eq ▸ (Lm.2 _ fF).2)
    refine ⟨_,(Lm'.2 _ (image _ fF)).1,⟨_,(e.mem _ _).mpr fF,jL,(Lm'.2 _ (image _ fF)).2⟩,?_⟩
    rintro y _ ⟨a,aF,La,L'a⟩
    obtain ⟨h,hF,rfl⟩ := (e.members _ _).mp aF
    have rh := map_at Lm ((e.graph _ _ _).mp La)
    exact (map_at Lm' L'a).symm.trans ((equal _ _ hF fF).mpr (rh.trans eq.symm)))
  have read f (fF : M.mem f F) : E.app H (e.j (M.app L f)) = E.app L' (e.j f) := by
    have xf : E.mem (e.j (M.app L f)) (e.j T) := (e.mem _ _).mpr (Lm.2 _ fF).1
    have g := (s.2 _ _ xf (Lm'.2 _ (image _ fF)).1).mpr
      ⟨_,(e.mem _ _).mpr fF,(e.graph _ _ _).mpr (Lm.2 _ fF).2,(Lm'.2 _ (image _ fF)).2⟩
    exact map_at hm g
  have ho : E.Onto H (e.j T) W := by
    intro y yw
    obtain ⟨a,aK,rfl⟩ := Lo' _ yw
    obtain ⟨f,fF,e'⟩ := reps _ aK
    exact ⟨e.j (M.app L f),(e.mem _ _).mpr (Lm.2 _ fF).1,(read _ fF).trans e'.symm⟩
  have preserves x y (xT : E.mem x (e.j T)) (yT : E.mem y (e.j T)) :
      E.mem (E.app H x) (E.app H y) ↔ E.mem x y := by
    obtain ⟨a,aT,rfl⟩ := (e.members _ _).mp xT
    obtain ⟨b,bT,rfl⟩ := (e.members _ _).mp yT
    obtain ⟨f,fF,eq⟩ := Lo _ aT
    obtain ⟨h,hF,rh⟩ := Lo _ bT
    rw [←eq,←rh,read _ fF,read _ hF]
    exact (less _ _ fF hF).trans (e.mem _ _).symm
  obtain ⟨eq,idem⟩ := ordinal_iso_literal_identity (ord_image e To) Wo hm ho preserves
  subst W
  exact ⟨F,T,L,ν,K,L',Fsh,To,Lm,Lo,νspec,Ksh,Lm',Lo',
    fun f fF => (read _ fF).symm.trans (idem _ ((e.mem _ _).mpr (Lm.2 _ fF).1)),Llt'⟩

end IU13B1.Large
