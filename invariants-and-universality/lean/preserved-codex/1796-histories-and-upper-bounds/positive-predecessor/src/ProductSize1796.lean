import ProductIdentities1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

theorem omega_le {k : M.obj} (h : M.InfiniteCard k) : M.AtMost M.omega k :=
  sub_bound (h.2.elim (fun e => e.symm ▸ (show M.sub M.omega M.omega from fun _ p => p))
    (h.1.1.1 _))

theorem count_power {κ : M.obj} (hk : M.InfiniteCard k)
    (eq : M.Equinum (M.power k) κ) : M.CountablePower κ := by
  obtain ⟨P,p⟩ := M.cartesian M.omega k
  obtain ⟨F,f⟩ := M.map_space M.omega κ
  have bound := ZFCModel.trans (power_mono (prod_size hk p (omega_le hk) (M.refl_bound _)))
    (small_of_equinum eq)
  refine ⟨F,f,antisymm (ZFCModel.trans ?_ bound) (M.constants f)⟩
  obtain ⟨g,m,i⟩ := sym_bound eq
  obtain ⟨R,r⟩ := M.relate F (M.power P) (push M.omega (M.env g))
    (fun s => ∀ j a U, M.mem j (s 2) → M.atPair (s 0) j a → M.atPair (s 3) a U →
      ∀ y, M.mem y U ↔ M.atPair (s 1) j y) (by sets16410)
  change M.Rel F (M.power P) R (fun x C => ∀ j a U, M.mem j M.omega →
    M.atPair x j a → M.atPair g a U → ∀ y, M.mem y U ↔ M.atPair C j y) at r
  apply disjoint_codes r
  · intro x hx
    have u := (f _).mp hx
    obtain ⟨C,c⟩ := M.relate M.omega k (push x (M.env g)) (fun s =>
      ∃ a U, M.atPair (s 2) (s 0) a ∧ M.atPair (s 3) a U ∧ M.mem (s 1) U) (by sets16410)
    change M.Rel M.omega k C (fun j y => ∃ a U, M.atPair x j a ∧ M.atPair g a U ∧ M.mem y U) at c
    refine ⟨C,(M.laws.power_spec _ _).mpr (fun z hz => (p _).mpr (c.1 _ hz)),?_⟩
    intro j a U hj ja au y
    constructor
    · intro hy
      have yk := (M.laws.power_spec _ _).mp (pair_domain m au).2 _ hy
      exact (c.2 _ _ hj yk).mpr ⟨a,U,ja,au,hy⟩
    · intro hit
      obtain ⟨_,_,b,V,jb,bv,yv⟩ := (domain_rel c j y).mp hit
      have ea := (map_at u jb).symm.trans (map_at u ja)
      subst b
      exact ((map_at m bv).symm.trans (map_at m au)) ▸ yv
  · intro x y C hx hy _ a b
    have u := (f _).mp hx
    have v := (f _).mp hy
    apply M.map_ext u v
    intro j hj
    obtain ⟨xa,ex⟩ := u.2 _ hj
    obtain ⟨ya,ey⟩ := v.2 _ hj
    apply i _ _ xa ya
    exact M.laws.ext _ _ fun z => (a _ _ _ hj ex (m.2 _ xa).2 z).trans
      (b _ _ _ hj ey (m.2 _ ya).2 z).symm

def Keeps (M : ZFCModel.{0}) (f B : M.obj) :=
  (∀ z x, M.atPair B z x → M.atPair f z x) ∧
    ∀ z x, M.atPair f z x → ¬M.atPair B z x → Default M z x

theorem restricted_size {Q Z κ : M.obj} (L : Family M k Q Z) (R : Restricted G k Z)
    (hi : M.InfiniteCard κ) (cp : M.CountablePower κ) (low : M.AtMost k κ)
    (bound : M.AtMost Z κ) : M.AtMost G.carrier κ := by
  obtain ⟨P,p⟩ := M.cartesian Z k
  obtain ⟨S,s⟩ := M.cut (M.power P) (M.env M.omega)
    (fun z => M.AtMost (z 0) (z 1)) (by sets16410)
  have small := countable_family hi cp (prod_size hi p bound low) (S := S)
    (fun B h => ⟨(M.laws.power_spec _ _).mp ((s _).mp h).1,((s _).mp h).2⟩)
  obtain ⟨r,c⟩ := M.relate G.carrier S (M.env P)
    (fun z => Keeps M (z 0) (z 1)) (by unfold Keeps Default Components; sets16410)
  change M.Rel G.carrier S r (Keeps M) at c
  apply ZFCModel.trans _ small
  apply disjoint_codes c
  · intro f hf
    have u := ((R.sections _).mp hf).1
    obtain ⟨A,fin,sub,b⟩ := supported G R hf
    obtain ⟨B,v⟩ := M.relate A k (M.env f) (fun z => M.atPair (z 2) (z 0) (z 1)) (by sets16410)
    change M.Rel A k B (fun j y => M.atPair f j y) at v
    have bp : M.sub B P := by
      intro w hw
      obtain ⟨a,x,ha,hx,rfl⟩ := v.1 _ hw
      exact prod_hit p (sub _ ha) hx
    have keep (a x) (e : M.atPair B a x) := ((domain_rel v a x).mp e).2.2
    have ba : M.AtMost B A := by
      obtain ⟨J,j⟩ := M.relate B A (M.env f)
        (fun z => ∃ x, z 0 = M.ordered (z 1) x ∧ M.atPair (z 2) (z 1) x) (by sets16410)
      change M.Rel B A J (fun w a => ∃ x, w = M.ordered a x ∧ M.atPair f a x) at j
      apply disjoint_codes j
      · intro w hw
        obtain ⟨a,x,ha,_,rfl⟩ := v.1 _ hw
        exact ⟨a,ha,x,rfl,keep _ _ hw⟩
      · rintro _ _ a _ _ _ ⟨x,rfl,ax⟩ ⟨y,rfl,ay⟩
        rw [← map_at u ax,← map_at u ay]
    obtain ⟨n,hn,e⟩ := fin
    have bo := ZFCModel.trans ba (ZFCModel.trans (small_of_equinum e)
      (sub_bound (M.omega_ord.1 _ hn)))
    refine ⟨B,(s _).mpr ⟨(M.laws.power_spec _ _).mpr bp,bo⟩,keep,?_⟩
    intro z x hit no
    obtain ⟨hz,hx⟩ := pair_domain u hit
    obtain ⟨H,d,_,rfl,_⟩ := L _ hz
    exact (default_iff H).mpr ((map_at u hit).symm.trans
      (b _ _ hz (fun t => no ((v.2 _ _ t hx).mpr hit))))
  · intro x y B hx hy _ a b
    apply section_ext L R.sections hx hy
    intro H d z
    have mx := ((R.sections _).mp hx).1
    have my := ((R.sections _).mp hy).1
    by_cases ex : M.atPair B (diagram H d) (M.app x (diagram H d))
    · exact (map_at my (b.1 _ _ ex)).symm
    by_cases ey : M.atPair B (diagram H d) (M.app y (diagram H d))
    · exact map_at mx (a.1 _ _ ey)
    exact ((default_iff H).mp (a.2 _ _ (mx.2 _ z).2 ex)).trans
      ((default_iff H).mp (b.2 _ _ (my.2 _ z).2 ey)).symm

end IU1796.Ground
