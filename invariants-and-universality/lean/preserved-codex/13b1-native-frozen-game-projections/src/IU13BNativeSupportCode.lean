import IU13BNativeBranchInclusion

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge
open IU13B1.Large (sub_image)

namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}} {F d Q x : M.obj}

def PassBranch (M : ZFCModel.{0}) (Q : M.obj) :=
  ∃ b, M.Map b M.omega M.omega ∧ ∀ n, M.mem n M.omega →
    ∃ s, M.Map s n M.omega ∧ M.sub s b ∧ M.mem s Q

def SupportWordCode (M : ZFCModel.{0}) (F d Q x : M.obj) :=
  ∀ i, M.mem i x ↔ M.mem i M.omega ∧ ∃ s, M.mem s F ∧ M.atPair d s i ∧ M.mem s Q

def PrefixClosed (M : ZFCModel.{0}) (F Q : M.obj) :=
  ∀ s t, M.mem s F → M.mem t Q → M.sub s t → M.mem s Q

theorem exists_supportWordCode (M : ZFCModel.{0}) (F d Q : M.obj) :
    ∃ x, SupportWordCode M F d Q x := by
  obtain ⟨x,e⟩ := M.cut M.omega (push F (push d (M.env Q)))
    (fun u => ∃ s, M.mem s (u 1) ∧ M.atPair (u 2) s (u 0) ∧ M.mem s (u 3)) (by sets16410)
  exact ⟨x,e⟩

private theorem supportWord_valid (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (h : SupportWordCode M F d Q x) (closed : PrefixClosed M F Q) : valid M F d x := by
  intro s t i j sf tf st ds dt jx
  obtain ⟨_,u,uf,du,uq⟩ := (h _).mp jx
  have eq := di _ _ tf uf ((map_at dm dt).trans (map_at dm du).symm)
  subst u
  exact (h _).mpr ⟨(pair_domain dm ds).2,s,sf,ds,closed _ _ sf uq st⟩

theorem passBranch_iff_code (w : words M F) (dm : M.Map d F M.omega)
    (di : M.InjOn d F) (h : SupportWordCode M F d Q x) :
    PassBranch M Q ↔ branch M M.omega d x := by
  constructor
  · rintro ⟨b,bm,br⟩
    refine ⟨b,bm,?_⟩
    intro n hn
    obtain ⟨s,sm,sb,sq⟩ := br _ hn
    have sf := (w _).mpr ⟨n,hn,sm⟩
    obtain ⟨iw,di⟩ := dm.2 _ sf
    exact ⟨s,_,sm,sb,di,(h _).mpr ⟨iw,s,sf,di,sq⟩⟩
  · rintro ⟨b,bm,br⟩
    refine ⟨b,bm,?_⟩
    intro n hn
    obtain ⟨s,i,sm,sb,ds,sx⟩ := br _ hn
    obtain ⟨_,t,tf,dt,tq⟩ := (h _).mp sx
    have eq := di _ _ ((w _).mpr ⟨n,hn,sm⟩) tf
      ((map_at dm ds).trans (map_at dm dt).symm)
    exact ⟨s,sm,sb,eq.symm ▸ tq⟩

theorem supportWordCode_check (e : Inclusion M E) (h : SupportWordCode M F d Q x) :
    SupportWordCode E (e.j F) (e.j d) (e.j Q) (e.j x) := by
  intro i
  constructor
  · intro ix
    obtain ⟨i,ix₀,rfl⟩ := (e.members _ _).mp ix
    obtain ⟨iw,s,sf,ds,sq⟩ := (h _).mp ix₀
    exact ⟨e.natural ▸ (e.mem _ _).mpr iw,e.j s,(e.mem _ _).mpr sf,
      (e.graph _ _ _).mpr ds,(e.mem _ _).mpr sq⟩
  · rintro ⟨iw,s,sf,ds,sq⟩
    obtain ⟨i,iw₀,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ iw)
    obtain ⟨s,sf₀,rfl⟩ := (e.members F _).mp sf
    exact (e.mem _ _).mpr ((h _).mpr ⟨iw₀,s,sf₀,(e.graph _ _ _).mp ds,(e.mem _ _).mp sq⟩)

/-- A genuine ground set of internally finite passing words has exactly
the same full Baire-branch existence after inclusion. Used for finite
analytic support once the unchanged bounded prefix tests produce Q. -/
theorem passing_support_check (e : Inclusion M E) (w : words M F)
    (dm : M.Map d F M.omega) (di : M.InjOn d F) (q : PrefixClosed M F Q) :
    PassBranch E (e.j Q) ↔ PassBranch M Q := by
  obtain ⟨x,xcode⟩ := exists_supportWordCode M F d Q
  have xr : real M x := (M.laws.power_spec _ _).mpr (fun _ h => ((xcode _).mp h).1)
  have xv := supportWord_valid dm di xcode q
  have dme : E.Map (e.j d) (e.j F) E.omega :=
    e.natural ▸ IU13B.ModelBT.Wadge.Projective.map_image e dm
  have die : E.InjOn (e.j d) (e.j F) := by
    intro a b ha hb eq
    obtain ⟨a,ha₀,rfl⟩ := (e.members _ _).mp ha
    obtain ⟨b,hb₀,rfl⟩ := (e.members _ _).mp hb
    rw [IU13B.ModelBT.Wadge.Projective.app_image e dm ha₀,
        IU13B.ModelBT.Wadge.Projective.app_image e dm hb₀] at eq
    exact congrArg e.j (di _ _ ha₀ hb₀ (e.inj _ _ eq))
  exact (passBranch_iff_code (words_check e w) dme die (supportWordCode_check e xcode)).trans
    ((branch_check_iff e w dm di xr xv).trans (passBranch_iff_code w dm di xcode).symm)

end IU13B1.NativeProjection
