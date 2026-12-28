import IU11121RowsRayRoster
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem ray_nested (bi : BorelI V.toSets i b) (prod : ProdSet V.toSets i i p)
    (ro : RayRoster V i o p d e ρ ν f g) (mq : V.mem q o) (mr : V.mem r o) :
    V.sub (V.app g q) (V.app g r) ∨ V.sub (V.app g r) (V.app g q) := by
  by_cases h : V.sub (V.app g q) (V.app g r)
  · exact .inl h
  right
  obtain ⟨a,ma,no⟩ : ∃ a, V.mem a (V.app g q) ∧ ¬ V.mem a (V.app g r) := by
    by_contra no
    exact h fun a m => Classical.byContradiction fun n => no ⟨a,m,n⟩
  obtain ⟨p₁,x,y,rfl,nq⟩ := ((ro.2.2 _ mq).2.2 _).mp ma
  obtain ⟨mx,my⟩ := (prod_mem prod).mp p₁
  intro t mt
  obtain ⟨p₂,z,w,rfl,nr⟩ := ((ro.2.2 _ mr).2.2 _).mp mt
  obtain ⟨mz,mw⟩ := (prod_mem prod).mp p₂
  apply (ray_member ro prod mq _ _).mpr
  refine ⟨mz,mw,?_⟩
  rcases cut_total (interval_cut bi.1 my) (interval_cut bi.1 mw) with h|h
  · exact (no ((ray_member ro prod mr _ _).mpr ⟨mx,my,fun m => nr (h _ m)⟩)).elim
  exact fun m => nq (h _ m)

theorem tails_complement (sig : Sigma V.toSets p d) (mf : V.Map f o d) (sub : V.sub J o) :
    ∃ F, V.Map F J d ∧ ∀ q, V.mem q J → V.app F q = omitE V p (V.app f q) := by
  obtain ⟨r,hr⟩ := V.relate J d (push p (V.env f))
    (fun s => ∃ a, V.atPair (s 3) (s 0) a ∧ Diff V.toSets (s 2) a (s 1))
    (by unfold Diff;sets16410)
  obtain ⟨F,mF,rf⟩ := select hr fun q m =>
    ⟨_,inO (sigma_field sig) sig.2.1 (mf.2 _ (sub q m)).1,_,(mf.2 _ (sub _ m)).2,onO _ _ _⟩
  refine ⟨F,mF,?_⟩
  intro q mq
  obtain ⟨a,k,h⟩ := rf _ mq
  change V.atPair f q a at k
  rw [map_at mf k]
  exact V.laws.ext _ _ fun z => (h z).trans (onO _ _ _ z).symm

theorem tails_transfer (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (be : BaseField V b i e) (se : Sigma V.toSets p e) (ed : V.sub e d)
    (base : SameBase V e ρ ν) (ho : UnitOne V.toSets o)
    (ro : RayRoster V i o p d e ρ ν f g) (sub : V.sub J o)
    (ma : V.mem a d) (mt : V.mem t d) (sa : LowerSide V i a)
    (ha : StripMatch V e ρ a ν t)
    (cover : ∀ z, V.mem z p → (¬ V.mem z t ↔ ∃ q, V.mem q J ∧ ¬ V.mem z (V.app g q))) :
    ∃ s, V.mem s d ∧ V.app ρ s = V.empty ∧ ∀ z, V.mem z p → ¬ V.mem z s →
      (¬ V.mem z a ↔ ∃ q, V.mem q J ∧ ¬ V.mem z (V.app f q)) := by
  obtain ⟨F,mF,rF⟩ := tails_complement pr.1 ro.1 sub
  obtain ⟨G,mG,rG⟩ := tails_complement pr.1 ro.2.1 sub
  have al := sigma_field pr.1
  have R₀ := law.2.2.1
  have mass := match_total R₀ pr se (inO al al.2.1 ma) (inO al al.2.1 mt)
    (match_complement R₀ pr ed base ma mt ha)
  have masses (q) (mq : V.mem q J) : V.app ρ (V.app F q) = V.app ν (V.app G q) := by
    rw [rF _ mq,rG _ mq]
    have m := sub q mq
    have l := (ro.1.2 _ m).1
    have h := (ro.2.1.2 _ m).1
    exact match_total R₀ pr se (inO al al.2.1 l) (inO al al.2.1 h)
      (match_complement R₀ pr ed base l h (ro.2.2 _ m).2.1)
  have le (q) (mq : V.mem q J) :
      V.app ρ (omitE V (V.app F q) (omitE V p a)) = V.empty := by
    have m := sub q mq
    have inc : V.sub t (V.app g q) := by
      intro z h
      by_contra no
      exact (cover z (event_subset pr.1 mt _ h)).mpr ⟨_,mq,no⟩ h
    have zero := match_excess law pr be se ed ma (ro.1.2 _ m).1 sa (ro.2.2 _ m).1
      mt (ro.2.1.2 _ m).1 ha (ro.2.2 _ m).2.1 inc
    apply null_down R₀ (inO al ma (ro.1.2 _ m).1) (inO al (mF.2 _ mq).1 (inO al al.2.1 ma)) _ zero
    intro z
    rw [rF _ mq,onO,onO,onO,onO]
    tauto
  have chain (q r) (mq : V.mem q J) (mr : V.mem r J) :
      V.sub (V.app G q) (V.app G r) ∨ V.sub (V.app G r) (V.app G q) := by
    rw [rG _ mq,rG _ mr]
    have flip {u v} (h : V.sub u v) : V.sub (omitE V p v) (omitE V p u) :=
      fun _ k => (onO _ _ _ _).mpr ⟨((onO _ _ _ _).mp k).1,fun m =>
        ((onO _ _ _ _).mp k).2 (h _ m)⟩
    exact ((ray_nested law.1.1 law.2.1.1 ro (sub _ mq) (sub _ mr)).imp flip flip).symm
  have cu : SmallUnion V J G (omitE V p t) := by
    intro z
    rw [onO]
    constructor
    · rintro ⟨m,n⟩
      obtain ⟨q,mq,k⟩ := (cover _ m).mp n
      exact ⟨_,mq,by rw [rG _ mq,onO];exact ⟨m,k⟩⟩
    rintro ⟨q,mq,k⟩
    rw [rG _ mq,onO] at k
    exact ⟨k.1,(cover _ k.1).mpr ⟨_,mq,k.2⟩⟩
  obtain ⟨s,ms,zs,k⟩ := chain_transfer R₀ pr (ZFCModel.trans (sub_bound sub) (unit_countable ho))
    mF mG (inO al al.2.1 ma) (inO al al.2.1 mt) mass masses le chain cu
  refine ⟨s,ms,zs,?_⟩
  intro z m n
  rw [← and_iff_right m (b := ¬ V.mem z a),← onO,k z n]
  exact exists_congr fun q => and_congr_right fun mq => by rw [rF _ mq,onO,and_iff_right m]

end
end IU11121.Spectra.FreshRows
