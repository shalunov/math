import IU846Changes
import IU822Boundary

/-! Pull back the dense-open requirements along replacement by the
opening prefix. For density one chooses a longer input prefix, meets
the requirement inside its patched cylinder, then restores the head. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal IU822Internal.DiagProb
namespace IU846.Laws
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K r n U B s : M}

theorem patchDense (h : d.Inputs K) (rc : E r d.C) (nn : d.N n) (du : denseOpen U) :
    ∃ V, denseOpen V ∧ ∀ x, mem x V ↔ binary x ∧ ∀ y, patch d r n x y → mem y U := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨V,ev⟩ := (zf842 h.zf).sep d.C (fun x => ∀ y, patch d r n x y → E y U) (by lfm)
  have e (x : M) : mem x V ↔ binary x ∧ ∀ y, patch d r n x y → mem y U := by
    simp only [memDef,binary822 h]
    exact ev x
  refine ⟨V,⟨⟨fun _ t => ((e _).mp t).1,?_⟩,?_⟩,e⟩
  · intro x xv
    obtain ⟨bx,ok⟩ := (e _).mp xv
    obtain ⟨y,p⟩ := patchExists h rc nn ((binary822 h _).mp bx)
    obtain ⟨k,nk,inner⟩ := du.1.2 _ (ok y p)
    refine ⟨k,nk,fun t bt tx => (e _).mpr ⟨bt,?_⟩⟩
    exact fun v pv => inner v ((binary822 h _).mpr pv.1)
      (patchAgree h ((nat822 h.zf _).mp nk) pv p tx)
  intro t k bt nk
  have z := zf822 h.zf
  have tc := (binary822 h _).mp bt
  obtain ⟨l,nl,kl,nl'⟩ := DenseChoice.above z nk ((nat822 h.zf _).mpr nn)
  obtain ⟨y,p⟩ := patchExists h rc nn tc
  obtain ⟨b,m,bb,nm,lm,by',inside⟩ := du.2 _ l ((binary822 h _).mpr p.1) nl
  have km : mem k m := lm.elim (fun eq => eq.symm ▸ kl) (fun u => nm.transitive z _ _ u kl)
  obtain ⟨x,u⟩ := patchExists h tc nn ((binary822 h _).mp bb)
  have pr : patch d r n x b := ⟨(binary822 h _).mp bb,
    agrees_trans (agrees_shorten by' (fun j jn => nl.transitive z _ _ nl' jn)) p.2.1,
    fun j nj jn v => (u.2.2 _ nj jn v).symm⟩
  refine ⟨x,m,(binary822 h _).mpr u.1,nm,.inr km,?_,?_⟩
  · intro j jk v
    by_cases jn : mem j n
    · exact u.2.1 j jn v
    have jl := nl.transitive z _ _ kl jk
    have nj := natSub h.zf ((nat822 h.zf _).mp nk) _ ((memDef _ _).mp jk)
    have out := mt (memDef _ _).mpr jn
    exact (app822 _ _ _).trans ((u.2.2 _ nj out _).trans
      ((app822 _ _ _).symm.trans ((by' j jl v).trans
        ((app822 _ _ _).trans ((p.2.2 _ nj out _).trans (app822 _ _ _).symm)))))
  intro a ba ax
  exact (e _).mpr ⟨ba,fun v pv => inside v ((binary822 h _).mpr pv.1)
    (patchAgree h ((nat822 h.zf _).mp nm) pv pr ax)⟩

def badPatch (d : Data M) (r n F i A : M) :=
  spec A (fun x => E x d.C ∧ ∃ U y, ap F i U ∧ patch d r n x y ∧ ¬ E y U)

theorem patchResidual (h : d.Inputs K) (rc : E r d.C) (nn : d.N n)
    (bc : cantorSubset B)
    (good : ∀ x y, E x d.C → patch d r n x y → regularInput s y → E x B) :
    comeager B := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf822 h.zf
  obtain ⟨F,Y,⟨w,ow,fg⟩,read⟩ := zf_offSeq z s
  obtain rfl := zf_omega_unique z ow (omega822 h.zf)
  have ex (i : M) (_ : d.N i) : ∃! A, badPatch d r n F i A := by
    obtain ⟨A,e⟩ := (zf842 h.zf).sep d.C
      (fun x => ∃ U y, ap F i U ∧ patch d r n x y ∧ ¬ E y U) (by lfm)
    exact ⟨A,e,fun _ b => h.zf.unique b e⟩
  obtain ⟨D,ed⟩ := h.zf.power d.C
  obtain ⟨g,gg,eg⟩ := (zf842 h.zf).assign d.w (badPatch d r n F) (by lfm) (el D) ex
    (fun _ _ _ b => (ed _).mpr (fun _ e => ((b _).mp e).1))
  have seq : sequenceIn g D := ⟨_,omega822 h.zf,(graph822 _ _ _).mpr (fn842.mp gg)⟩
  apply comeager_of_dense_open bc seq
  · intro i A ni ia
    have ba := ((eg _ _).mp ((app822 _ _ _).mp ia)).2
    obtain ⟨U,iu,_⟩ := fg.2 i ((memDef _ _).mpr ((nat822 h.zf _).mp ni))
    obtain ⟨V,dv,e⟩ := patchDense h rc nn (offGraph.dense z ((read _ _ ni).mp iu))
    refine ⟨V,dv,?_⟩
    intro x
    rw [memDef,e]
    refine (ba _).trans ⟨?_,?_⟩
    · rintro ⟨xc,W,y,iw,p,no⟩
      obtain rfl := app_unique fg iu ((app822 _ _ _).mpr iw)
      exact ⟨(binary822 h _).mpr xc,fun t => no ((memDef _ _).mp (t.2 y p))⟩
    rintro ⟨bx,no⟩
    refine ⟨(binary822 h _).mp bx,?_⟩
    by_contra fail
    exact no ⟨bx,fun y p => (memDef _ _).mpr (Classical.byContradiction
      (fun m => fail ⟨U,y,(app822 _ _ _).mp iu,p,m⟩))⟩
  intro x bx ok
  have xc := (binary822 h _).mp bx
  obtain ⟨y,p⟩ := patchExists h rc nn xc
  apply (memDef _ _).mpr
  apply good x y xc p
  refine ⟨(binary822 h _).mpr p.1,?_⟩
  intro i ni
  have inn := (nat822 h.zf _).mp ni
  obtain ⟨U,iu,_⟩ := fg.2 i ((memDef _ _).mpr inn)
  obtain ⟨A,ia⟩ := gg.val inn
  apply (((read _ _ ni).mp iu) y).mp
  by_contra fail
  exact ok i A ni ((app822 _ _ _).mpr ia) ((memDef _ _).mpr
    ((((eg _ _).mp ia).2 _).mpr ⟨xc,U,y,(app822 _ _ _).mp iu,p,mt (memDef _ _).mpr fail⟩))

end IU846.Laws
