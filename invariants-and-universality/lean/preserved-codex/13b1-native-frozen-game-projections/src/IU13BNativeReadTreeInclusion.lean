import IU13BNativeSectionReadTreePrefix
import IU13BNativeRankTreeInclusion
import IU13BWordUpMaps

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge
open IU13B.ModelBT.Wadge.Projective (map_image)
open IU13B1.Large (sub_image)

namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
variable {F d κ T H C Y R : M.obj} {Y' R' : E.obj}

def SectionSupport (M : ZFCModel.{0}) (Y R m u s : M.obj) :=
  ∃ b f, M.sub b M.omega ∧ same M m u b ∧ M.mem f Y ∧ M.sub s f ∧ M.atPair R b f

def SupportAgreement (e : Inclusion M E) (Y R : M.obj) (Y' R' : E.obj) :=
  ∀ m u s, M.mem m M.omega → M.Map s m M.omega →
    (SectionSupport E Y' R' (e.j m) (e.j u) (e.j s) ↔ SectionSupport M Y R m u s)

private theorem sectionAt {n u p : M.obj} (h : SectionReadTree M F d Y R H) :
    M.mem (M.ordered n (M.ordered p u)) H ↔
      M.mem n M.omega ∧ M.sub u n ∧ M.sub p n ∧
      ∀ m s j, M.mem m M.omega → M.Map s m M.omega → M.mem s F →
       M.atPair d s j → M.mem j n → M.sub m n → (M.mem j p ↔ SectionSupport M Y R m u s) := by
  refine (h _).trans ⟨?_,fun q => ⟨n,u,p,rfl,q⟩⟩
  rintro ⟨m,u',p',eq,q⟩
  obtain ⟨a,b⟩ := ordered_inj (M := M) eq
  obtain ⟨c,d⟩ := ordered_inj (M := M) b
  exact a.symm ▸ c.symm ▸ d.symm ▸ q

private theorem sectionAtE {n u p : E.obj} (h : SectionReadTree E (e.j F) (e.j d) Y' R' (e.j H)) :
    E.mem (E.ordered n (E.ordered p u)) (e.j H) ↔
      E.mem n E.omega ∧ E.sub u n ∧ E.sub p n ∧
      ∀ m s j, E.mem m E.omega → E.Map s m E.omega → E.mem s (e.j F) →
       E.atPair (e.j d) s j → E.mem j n → E.sub m n → (E.mem j p ↔ SectionSupport E Y' R' m u s) := by
  exact sectionAt (M := E) h

private theorem check_sub {a b : M.obj} : E.sub (e.j a) (e.j b) ↔ M.sub a b :=
  ⟨fun i j k => (e.mem j b).mp (i (e.j j) ((e.mem j a).mpr k)),sub_image e⟩

private theorem check_window (a : SupportAgreement e Y R Y' R') {n u p : M.obj} :
    (∀ m s j, E.mem m E.omega → E.Map s m E.omega → E.mem s (e.j F) →
      E.atPair (e.j d) s j → E.mem j (e.j n) → E.sub m (e.j n) →
      (E.mem j (e.j p) ↔ SectionSupport E Y' R' m (e.j u) s)) ↔
    (∀ m s j, M.mem m M.omega → M.Map s m M.omega → M.mem s F →
      M.atPair d s j → M.mem j n → M.sub m n →
      (M.mem j p ↔ SectionSupport M Y R m u s)) := by
  constructor
  · intro h m s j hm sm sf ds jn mn
    exact (e.mem _ _).symm.trans (h (e.j m) (e.j s) (e.j j) (e.natural ▸ (e.mem _ _).mpr hm)
      (e.natural ▸ map_image e sm) ((e.mem _ _).mpr sf) ((e.graph _ _ _).mpr ds)
      ((e.mem _ _).mpr jn) (sub_image e mn) |>.trans (a _ _ _ hm sm))
  · intro h m s j hm sm sf ds jn mn
    obtain ⟨m₀,mw,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ hm)
    obtain ⟨s₀,ss,rfl⟩ := (e.members _ _).mp sf
    obtain ⟨j₀,jj,rfl⟩ := (e.members _ _).mp jn
    have mm : M.Map s₀ m₀ M.omega := inclusion_map_back e (e.natural.symm ▸ sm)
    exact (e.mem _ _).trans ((h _ _ _ mw mm ss ((e.graph _ _ _).mp ds)
      jj ((check_sub e).mp mn)).trans (a _ _ _ mw mm).symm)

theorem sectionReadTree_check (a : SupportAgreement e Y R Y' R')
    (h : SectionReadTree M F d Y R H) : SectionReadTree E (e.j F) (e.j d) Y' R' (e.j H) := by
  intro z
  constructor
  · intro hz
    obtain ⟨z₀,z₁,rfl⟩ := (e.members H _).mp hz
    obtain ⟨n,u,p,rfl,hn,us,ps,test⟩ := (h _).mp z₁
    exact ⟨e.j n,e.j u,e.j p,(e.ordered _ _).trans
      (congrArg (E.ordered (e.j n)) (e.ordered _ _)),e.natural ▸ (e.mem _ _).mpr hn,
      sub_image e us,sub_image e ps,(check_window e a).mpr test⟩
  · rintro ⟨n,u,p,rfl,hn,us,ps,test⟩
    obtain ⟨n₀,nw,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ hn)
    obtain ⟨u₀,uo,_,rfl⟩ := inclusion_finite_old e us (finite_of_le (sub_bound us) hn)
    obtain ⟨p₀,po,_,rfl⟩ := inclusion_finite_old e ps (finite_of_le (sub_bound ps) hn)
    have mt := (sectionAt h).mpr ⟨nw,uo,po,(check_window e a).mp test⟩
    have et := (e.mem _ _).mpr mt
    rw [e.ordered,e.ordered] at et
    exact et

theorem correspondingProduct_check (t : RankedTree M F d κ T)
    (h : SectionReadTree M F d Y R H) (j : CorrespondingProduct M T H C) :
    CorrespondingProduct E (e.j T) (e.j H) (e.j C) := by
  intro v
  constructor
  · intro hv
    obtain ⟨z,zC,rfl⟩ := (e.members C _).mp hv
    obtain ⟨n,p,g,q,rfl,tn,hn⟩ := (j _).mp zC
    refine ⟨e.j n,e.j p,e.j g,e.j q,by simp only [e.ordered],?_,?_⟩
    · simpa only [e.ordered] using (e.mem _ _).mpr tn
    · simpa only [e.ordered] using (e.mem _ _).mpr hn
  · rintro ⟨n,p,g,q,rfl,tn,hn⟩
    obtain ⟨z,zT,et⟩ := (e.members _ _).mp tn
    obtain ⟨v,vH,eh⟩ := (e.members _ _).mp hn
    obtain ⟨a,b,c,rfl,_⟩ := (t _).mp zT
    obtain ⟨i,k,m,rfl,_⟩ := (h _).mp vH
    simp only [e.ordered] at et eh
    obtain ⟨an,ex⟩ := ordered_inj (M := E) et
    obtain ⟨bp,cg⟩ := ordered_inj (M := E) ex
    obtain ⟨in₀,ey⟩ := ordered_inj (M := E) eh
    obtain ⟨mp,kq⟩ := ordered_inj (M := E) ey
    have q₀ := e.inj _ _ (in₀.trans an.symm)
    have q₁ := e.inj _ _ (mp.trans bp.symm)
    subst i
    subst m
    have vv := (j _).mpr ⟨a,b,c,k,rfl,zT,vH⟩
    have mem := (e.mem _ _).mpr vv
    simpa only [e.ordered,an,bp,cg,kq] using mem

end IU13B1.NativeProjection
