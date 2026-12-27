import IU8101FrozenHead

/-! The Borel quantification of lines 1572–1575, as an operation on
two arbitrary Borel inputs. The earlier prefix has domain I, the longer
one has domain K. A parameter r can occur only as r itself in its extension. -/
open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {X Dm C R E I K x r t A T : M.obj}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6400

def Pass (M : Model.{u}) (X E I K A T t : M.obj) :=
  ∀ r, M.mem r (Part M X I) → q M X E I r = rest M I t → M.mem r A →
    ∃ w, M.mem w (Part M X K) ∧ q M X E K w = t ∧ rest M I w = r ∧ M.mem w T

theorem passD (M : Model.{u}) (X E I K A T : M.obj) : D (base M) (Pass M X E I K A T) := by
  unfold Pass
  repeat' first | with_reducible apply qV | with_reducible apply restV | fo2

theorem finite_patch (a : M.sub I K) (k : M.sub K M.omega)
    (hx : M.mem x (Part M X K)) (ex : q M X E K x = t)
    (hr : M.mem r (Part M X I)) (er : q M X E I r = rest M I t) :
    ∃ z, M.mem z (Part M X K) ∧ q M X E K z = t ∧ rest M I z = r := by
  subst t
  let z := rest M K (patch M I x r)
  have l (i) (h : M.mem i K) : read M z i = if M.mem i I then read M r i else read M x i :=
    ((rest_spec _ _ _).2 _ h).trans ((patch_spec _ _ _ _).2 _ (k i h))
  refine ⟨z,(mem_part _ _ _ _).mpr ⟨(rest_spec _ _ _).1,fun i hi => ?_⟩,?_,?_⟩
  · rw [l i hi]
    split
    · exact ((mem_part _ _ _ _).mp hr).2 _ (by assumption)
    exact ((mem_part _ _ _ _).mp hx).2 _ hi
  · apply On.ext (q_spec _ _ _ _ _).1 (q_spec _ _ _ _ _).1
    intro i hi
    rw [(q_spec _ _ _ _ _).2 i hi,l i hi]
    by_cases b : M.mem i I
    · rw [ite_eq_left b,← (q_spec _ _ _ _ _).2 i b,er,(rest_spec _ _ _).2 i b]
    rw [ite_eq_right b,(q_spec _ _ _ _ _).2 i hi]
  · apply On.ext (rest_spec _ _ _).1 ((mem_part _ _ _ _).mp hr).1
    intro i hi
    rw [(rest_spec _ _ _).2 i hi,l i (a i hi),ite_eq_left hi]

def Miss (M : Model.{u}) (X E I K A T z : M.obj) :=
  M.mem (rest M I z) A ∧ ¬ Sat M X (hold M X E I) K T z

theorem miss_test (ad : AD M) (h : CBER M X Dm C R E) (a : M.sub I K)
    {m : N M} (k : M.sub K (initial M m.v))
    (b : (product M X Dm I).Borel ((product M X Dm I).test A))
    (c : (product M X Dm K).Borel ((product M X Dm K).test T)) :
    Test (product M X Dm K) (Miss M X E I K A T) := by
  have d : M.sub I (initial M m.v) := fun i u => k _ (a i u)
  have v := (restrictMap X Dm a).preimage ((bounded_chart h.codes d _).mp b)
  exact (test_of_borel ((restV (V.const I) (V.root M)).mem (V.const A))
    ((bounded_chart h.codes k _).mpr v)).and (saturation_test ad (h.holdHead I) k c).neg

theorem pass_iff (h : CBER M X Dm C R E) (a : M.sub I K) (k : M.sub K M.omega)
    (hx : M.mem x (Part M X K)) (A T : M.obj) :
    Pass M X E I K A T (q M X E K x) ↔
    ¬ ∃ z, M.mem z (Part M X K) ∧ q M X E K x = q M X E K z ∧ Miss M X E I K A T z := by
  constructor
  · rintro p ⟨z,hz,e,b,l⟩
    have v := (q_rest a X E z).trans (congrArg (rest M I) e.symm)
    obtain ⟨w,hw,f,r,j⟩ := p _ (rest_mem a hz) v b
    exact l ⟨w,hw,(hold_eq h a k hz hw).mpr ⟨e.symm.trans f.symm,r.symm⟩,j⟩
  intro l r hr e b
  obtain ⟨z,hz,f,w⟩ := finite_patch a k hx rfl hr e
  have s : Sat M X (hold M X E I) K T z := by
    apply not_not.mp
    exact fun u => l ⟨z,hz,f.symm,by rwa [w],u⟩
  obtain ⟨y,hy,g,t⟩ := s
  obtain ⟨u,v⟩ := (hold_eq h a k hz hy).mp g
  exact ⟨y,hy,u.symm.trans f,v.symm.trans w,t⟩

theorem pass_borel (ad : AD M) (h : CBER M X Dm C R E) (a : M.sub I K)
    {m : N M} (k : M.sub K (initial M m.v))
    (b : (product M X Dm I).Borel ((product M X Dm I).test A))
    (c : (product M X Dm K).Borel ((product M X Dm K).test T)) :
    (product M X Dm K).Borel (fun x => Pass M X E I K A T (q M X E K x.val)) := by
  let B := product M X Dm K
  have l := miss_test ad h a k b c
  let U := cut B (Miss M X E I K A T)
  have u : B.Borel (B.test U) := fun S σ => ⟨U,l.2 S σ,fun _ => Iff.rfl⟩
  have s := (saturation_test ad h k u).neg.borel
  intro S σ
  obtain ⟨W,v,w⟩ := s S σ
  refine ⟨W,v,fun x => (w x).trans ?_⟩
  refine Iff.trans ?_ (pass_iff h a (fun i b => prefix_sub m i (k i b)) x.property A T).symm
  apply not_congr
  apply exists_congr
  intro z
  apply and_congr_right
  intro hz
  exact and_congr Iff.rfl (cut_iff B l.1 ⟨z,hz⟩)

/-- The failure set is one actual Borel event on the finite joint
quotient. Here A is any parameter test and T is any block test. -/
theorem failure_cylinder (ad : AD M) (h : CBER M X Dm C R E) (a : M.sub I K)
    {m : N M} (k : M.sub K (initial M m.v))
    (b : (product M X Dm I).Borel ((product M X Dm I).test A))
    (c : (product M X Dm K).Borel ((product M X Dm K).test T)) :
    ∃ U, M.sub U (Q M X E K) ∧
      (∀ t, M.mem t (Q M X E K) → (M.mem t U ↔ ¬ Pass M X E I K A T t)) ∧
      (product M X Dm K).Borel (fun x => M.mem (q M X E K x.val) U) ∧
      (piChart M X Dm M.omega).Borel (fun x => M.mem (rest M K (q M X E M.omega x.val)) U) := by
  obtain ⟨U,u⟩ := sep (Q M X E K) (passD M X E I K A T).neg
  have w (t) (ht : M.mem t (Q M X E K)) : M.mem t U ↔ ¬ Pass M X E I K A T t :=
    (u _).trans (and_iff_right ht)
  let B := product M X Dm K
  have l : B.Borel (fun x => M.mem (q M X E K x.val) U) := by
    intro S σ
    obtain ⟨H,j,r⟩ := (pass_borel ad h a k b c) S σ
    have t := (test_of_borel (C:=B) (P:=fun x => M.mem x H)
      ((V.root M).mem (V.const H)) (by
        intro L τ
        obtain ⟨V,v,g⟩ := pass_borel ad h a k b c L τ
        exact ⟨V,v,fun x => (g x).trans (r x).symm⟩)).neg
    obtain ⟨V,v,g⟩ := t.borel S σ
    exact ⟨V,v,fun x => (g x).trans ((not_congr (r x)).trans (w _ (q_mem x.property)).symm)⟩
  refine ⟨U,fun _ e => ((u _).mp e).1,w,l,?_⟩
  have d : M.sub K M.omega := fun i z => prefix_sub m i (k i z)
  have o := (restrictMap X Dm d).preimage ((bounded_chart h.codes k _).mp l)
  intro S σ
  obtain ⟨V,v,g⟩ := o S σ
  refine ⟨V,v,fun x => (g x).trans ?_⟩
  change M.mem (q M X E K (rest M K x.val)) U ↔ _
  rw [q_rest d]

end IU8101.FO
