import IU13BNativeMSPowerInter

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
variable {k B U : M.obj}

theorem small_extension_support_measure
    (hk : M.Ordinal k) (hω : M.mem M.omega k) (small : Small M k A.carrier)
    (fil : PowerFilter M B U) (dec : PowerDecision M B U) (complete : CompleteOn M k U)
    (scope : ∀ X, M.mem X U → M.sub X B) :
    ∃ ν, PowerFilter (extension A g) (check A g B) ν ∧
      PowerDecision (extension A g) (check A g B) ν ∧
      CompleteOn (extension A g) (check A g k) ν ∧
      ∀ X, (extension A g).mem X ν ↔ (extension A g).sub X (check A g B) ∧
        ∃ Y, M.mem Y U ∧ (extension A g).sub (check A g Y) X := by
  let E := extension A g
  let e : Inclusion M E := ⟨check A g,fun _ _ p => check_injective A g p,old_members A g⟩
  obtain ⟨ν,h⟩ := E.cut (E.power (e.j B)) (E.env (e.j U))
    (fun s => ∃ Y, E.mem Y (s 1) ∧ E.sub Y (s 0)) (by sets16410)
  have h' X : E.mem X ν ↔ E.sub X (e.j B) ∧ ∃ Y, M.mem Y U ∧ E.sub (e.j Y) X := by
    rw [h,E.laws.power_spec]
    change (_ ∧ ∃ Y, E.mem Y (e.j U) ∧ E.sub Y X) ↔ _
    refine and_congr_right fun _ => ?_
    exact ⟨fun ⟨Y,hy,s⟩ => by
      obtain ⟨Z,hZ,rfl⟩ := (e.members _ _).mp hy
      exact ⟨Z,hZ,s⟩,fun ⟨Y,hy,s⟩ => ⟨_,(e.mem _ _).mpr hy,s⟩⟩
  have lift_sub {X Y} (h : M.sub X Y) : E.sub (e.j X) (e.j Y) := by
    intro x hx
    obtain ⟨a,aX,rfl⟩ := (e.members _ _).mp hx
    exact (e.mem _ _).mpr (h _ aX)
  refine ⟨ν,⟨(h' _).mpr ⟨fun _ h => h,B,fil.1,fun _ h => h⟩,?_,?_⟩,?_,?_,h'⟩
  · intro X Xν
    obtain ⟨_,Y,y,s⟩ := (h' _).mp Xν
    obtain ⟨x,xy⟩ := fil.2.1 _ y
    exact ⟨e.j x,s _ ((e.mem _ _).mpr xy)⟩
  · intro X Y xν xy yB
    obtain ⟨_,Z,z,s⟩ := (h' _).mp xν
    exact (h' _).mpr ⟨yB,Z,z,fun a az => xy _ (s _ az)⟩
  · intro X xB
    obtain ⟨D,r⟩ := E.relate (e.j (M.succ M.empty)) (e.j B) (E.env X)
      (fun s => E.mem (s 1) (s 2)) (by sets16410)
    change E.Rel (e.j (M.succ M.empty)) (e.j B) D (fun _ b => E.mem b X) at r
    let b := M.empty
    have bB : M.mem b (M.succ M.empty) := (M.mem_succ _ _).mpr (.inr rfl)
    obtain ⟨I,pr,T,t⟩ := IU13B1.MeasureRows.rows A g D (M.succ M.empty) B
    obtain ⟨Y,hY,const⟩ := support_rows_small (R := T) dec complete scope
      (small_product hk hω ⟨_,hk.1 _ hω _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1),M.refl_bound _⟩ small pr)
    obtain ⟨y,hy⟩ := fil.2.1 _ hY
    have yE : E.mem (e.j y) (e.j B) := (e.mem _ _).mpr (scope _ hY _ hy)
    have bE : E.mem (e.j b) (e.j (M.succ M.empty)) := (e.mem _ _).mpr bB
    have agrees a (aY : E.mem a (e.j Y)) : E.mem a X ↔ E.mem (e.j y) X := by
      obtain ⟨c,cy,rfl⟩ := (e.members _ _).mp aY
      have cE : E.mem (e.j c) (e.j B) := (e.mem _ _).mpr (scope _ hY _ cy)
      have cr : E.mem (e.j c) X ↔ ∃ p ∈ G, M.atPair T (M.ordered b p) c :=
        (r.2 _ _ bE cE).symm.trans (t _ bB _ (scope _ hY _ cy))
      have yr : E.mem (e.j y) X ↔ ∃ p ∈ G, M.atPair T (M.ordered b p) y :=
        (r.2 _ _ bE yE).symm.trans (t _ bB _ (scope _ hY _ hy))
      exact cr.trans ((exists_congr (fun p => and_congr_right fun hp =>
        const _ ((pr _).mpr ⟨_,_,bB,(A.valid _).mpr (g.valid _ hp),rfl⟩) _ _ cy hy)).trans yr.symm)
    rcases Classical.em (E.mem (e.j y) X) with a|a
    · exact .inl ((h' _).mpr ⟨xB,Y,hY,fun j hj => (agrees _ hj).mpr a⟩)
    · exact .inr ⟨e.j Y,(h' _).mpr ⟨lift_sub (scope _ hY),Y,hY,fun _ h => h⟩,
        fun j hj z => a ((agrees _ hj).mp z)⟩
  · intro d F dk fm
    obtain ⟨j,jk,rfl⟩ := (e.members _ _).mp dk
    obtain ⟨R,s⟩ := E.relate (e.j j) (e.j B) (E.env F)
      (fun q => ∃ D, E.atPair (q 2) (q 0) D ∧ E.mem (q 1) D) (by sets16410)
    change E.Rel (e.j j) (e.j B) R (fun i x => ∃ D, E.atPair F i D ∧ E.mem x D) at s
    obtain ⟨I,t,D,code⟩ := IU13B1.MeasureRows.rows A g R j B
    obtain ⟨Y,hY,const⟩ := support_rows_small (R := D) dec complete scope
      (small_product hk hω ⟨j,jk,M.refl_bound _⟩ small t)
    refine ⟨e.j Y,(h' _).mpr ⟨lift_sub (scope _ hY),Y,hY,fun _ h => h⟩,?_⟩
    intro i ij x xy
    obtain ⟨i',ij',rfl⟩ := (e.members _ _).mp ij
    obtain ⟨x',xY,rfl⟩ := (e.members _ _).mp xy
    have ip : E.mem (e.j i') (e.j j) := (e.mem _ _).mpr ij'
    have xB : E.mem (e.j x') (e.j B) := (e.mem _ _).mpr (scope _ hY _ xY)
    obtain ⟨_,Z,hZ,zF⟩ := (h' _).mp (fm.2 _ ip).1
    obtain ⟨W,hW,wy,wz⟩ := power_measure_inter hk hω complete hY hZ
    obtain ⟨a,aW⟩ := fil.2.1 _ hW
    have aB : E.mem (e.j a) (e.j B) := (e.mem _ _).mpr (scope _ hY _ (wy _ aW))
    have aZ : E.mem (e.j a) (e.j Z) := (e.mem _ _).mpr (wz _ aW)
    have re := (s.2 _ _ ip aB).mpr ⟨_,(fm.2 _ ip).2,zF _ aZ⟩
    obtain ⟨p,pG,rp⟩ := (code _ ij' _ (scope _ hY _ (wy _ aW))).mp re
    have pI := (t _).mpr ⟨i',p,ij',(A.valid _).mpr (g.valid _ pG),rfl⟩
    have rp' := (const _ pI _ _ (wy _ aW) xY).mp rp
    have re' := (code _ ij' _ (scope _ hY _ xY)).mpr ⟨p,pG,rp'⟩
    obtain ⟨Z',fZ',xZ'⟩ := (s.2 _ _ ip xB).mp re'
    exact (map_at fm fZ').symm ▸ xZ'

end IU13B1.Large
