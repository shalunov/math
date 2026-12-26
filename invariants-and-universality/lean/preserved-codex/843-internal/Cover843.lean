import Fair843
open IU823FO IU16410 Classical
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4200
open IU821FO (Small Hit OpenAt AllOpen Cyl Mark InCyl)
open IU842 (G NN Mass mass law sub allY)

theorem hit_exact (E r : Real M) (j n : N M) :
    Hit E j n (Cyl r n) ↔ ∃ t, lo t ≤ n ∧ Mark E j t ∧ InCyl r t := by
  constructor
  · rintro ⟨a,e,t,h,ht,ha⟩
    have u := IU821FO.own r n
    rw [e] at u
    exact ⟨t,h,ht,ha.transfer ((IU821FO.agreeCyl u).mono h)⟩
  · exact fun u => ⟨r,rfl,u⟩

theorem is_tape {t : M.obj} (h : M.mem t (C M)) : (view M t).v = t :=
  congrArg Real.v (view_eq (⟨t,(M.power_spec _ _).mp h⟩ : Real M))

theorem row_mass {m : M.obj} (hm : Coin M m) {E : Real M} (small : Small E)
    (j : N M) :
    ∃ a, sub a (C M) ∧ (∀ r : Real M, M.mem r.v a ↔ OpenAt E j r) ∧
      mass (sameZF M) m a ≤ (idx j).fee := by
  let h := sameZF M
  obtain ⟨f,ff,df⟩ := event_series (C M) (fun n t => Hit E j n (Cyl (view M t) n))
    (fun dn dt => IU821FO.hitD (RV.const _) (Num.const _) dn (IU821FO.cylD (RV.view dt) dn))
  have atReal (n : N M) b (hb : G f n.v b) (r : Real M) :
      M.mem r.v b ↔ Hit E j n (Cyl r n) := by
    rw [df n b hb,view_eq,and_iff_right (real_mem _)]
  have gr : IU842.growing f := by
    intro i k a b ik ia kb x xa
    let u : N M := ⟨i,(ff.typed ia).1⟩
    let v : N M := ⟨k,(ff.typed kb).1⟩
    obtain ⟨xc,hx⟩ := (df u a ia x).mp xa
    obtain ⟨t,ht,mk,ic⟩ := (hit_exact _ _ _ _).mp hx
    exact (df v b kb x).mpr ⟨xc,(hit_exact _ _ _ _).mpr ⟨t,ll ht (le_of_lt ik),mk,ic⟩⟩
  obtain ⟨a,ax,ua⟩ := (h.fullField (C M)).unions f ff
  refine ⟨a,ax,?_,h.limitLe hm.1.1 ff ua gr ax ?_⟩
  · intro r
    constructor
    · intro t
      obtain ⟨i,b,ni,ib,br⟩ := (ua _).mp t
      obtain ⟨w,_,mk,ic⟩ := (hit_exact _ _ _ _).mp ((atReal ⟨i,ni⟩ b ib r).mp br)
      exact ⟨w,mk,ic⟩
    · rintro ⟨t,mk,ic⟩
      obtain ⟨b,tb⟩ := ff.val (lo t).ok
      exact (ua _).mpr ⟨_,_,(lo t).ok,tb,
        (atReal (lo t) b tb r).mpr ((hit_exact _ _ _ _).mpr ⟨t,IU823FO.refl _,mk,ic⟩)⟩
  · intro i b ib
    let n : N M := ⟨i,(ff.typed ib).1⟩
    have e := hm.2 n _ _ (IU821FO.hit_count E j n) (fun _ => IU821FO.hit_level) b
      (ff.typed ib).2 (atReal n b ib)
    rw [e]
    exact hit_budget small j n

theorem cover_null {m : M.obj} (hm : Coin M m) {E : Real M} (small : Small E) :
    ∃ a, sub a (C M) ∧ G m a M.empty ∧ ∀ r : Real M, M.mem r.v a ↔ AllOpen E r := by
  obtain ⟨a,ha⟩ := sep (C M) (p:=fun t => AllOpen E (view M t))
    (IU821FO.allOpenD (RV.const _) (RV.view (V.root M)))
  have ax : sub a (C M) := fun t ht => ((ha t).mp ht).1
  have zero : mass (sameZF M) m a = 0 := by
    apply le_antisymm _ (Mass.nn _)
    apply NN.squeeze
    intro i
    rw [zero_add]
    obtain ⟨b,bx,hb,le⟩ := row_mass hm small (num i)
    apply le_trans _ le
    apply (sameZF M).massMono hm.1.1 _ bx
    intro t ht
    obtain ⟨hc,u⟩ := (ha t).mp ht
    have hh := (hb (view M t)).mpr (u (num i))
    rwa [is_tape hc] at hh
  have g := (sameZF M).atMass hm.1.1 ax
  rw [zero] at g
  exact ⟨a,ax,g,fun r => by rw [ha,view_eq,and_iff_right (real_mem _)]⟩

theorem null_pair {m a b : M.obj} (hm : Coin M m)
    (ax : sub a (C M)) (ga : G m a M.empty) (bx : sub b (C M)) (gb : G m b M.empty) :
    ∃ d, sub d (C M) ∧ G m d M.empty ∧ ∀ t, M.mem t d ↔ M.mem t a ∨ M.mem t b := by
  let h := sameZF M
  obtain ⟨d,hd⟩ := h.union a b
  have dx : sub d (C M) := fun t ht => ((hd t).mp ht).elim (ax t) (bx t)
  have e := h.massUnionLe hm.1.1 ax bx hd
  have ea : mass h m a = 0 := Mass.ext (h.valMass hm.1.1 ga)
  have eb : mass h m b = 0 := Mass.ext (h.valMass hm.1.1 gb)
  rw [ea,eb,zero_add] at e
  have g := h.atMass hm.1.1 dx
  rw [le_antisymm e (Mass.nn _)] at g
  exact ⟨d,dx,g,hd⟩

theorem sample_envelope (ad : AD M) {Y q s m : M.obj} (hq : Maps M (C M) Y q)
    (hc : CountableOnto M Y q) (hs : Maps M (C M) (C M) s)
    (hm : Coin M m) (A g : M.obj) :
    ∃ h : Fn M, Inside h ∧ ∃ a, sub a (C M) ∧ G m a M.empty ∧
      ∀ r, M.mem r (C M) → ¬ M.mem r a → AtClass M q A g (read M q (read M s r)) h := by
  obtain ⟨h,ih,E,small,b,bx,gb,hb⟩ := class_envelope ad hq hc hs hm.1.1 A g
  obtain ⟨a,ax,ga,ha⟩ := cover_null hm small
  obtain ⟨d,dx,gd,hd⟩ := null_pair hm ax ga bx gb
  refine ⟨h,ih,d,dx,gd,?_⟩
  intro t ht td
  let r : Real M := ⟨t,(M.power_spec _ _).mp ht⟩
  exact hb r (fun u => td ((hd t).mpr (.inl ((ha r).mpr u))))
    (fun v => td ((hd t).mpr (.inr v)))
end IU843FO
