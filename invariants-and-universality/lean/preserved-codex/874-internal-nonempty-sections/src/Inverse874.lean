import Pigeon874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}
open F

namespace ZF
variable (z : ZF M) {I a G C x A g : M.obj}
include z

theorem fix_step (hi : KF M I) (ag : action M C I a G)
    (ha : M.sub A I) (hx : M.mem x I) (hg : M.mem g G)
    (fix : ∀ i, M.mem i A → M.app g i = i) :
    ∃ k, M.mem k G ∧ (∀ i, M.mem i A → M.app k i = i) ∧ M.app k (M.app g x) = x := by
  obtain ⟨gm,gi,_,_,gc⟩ := ag.2.2 g hg
  let y := M.app g x
  let p := ex (both (.mem 0 2) (both
    (.all (.imp (.mem 0 4) (graphF 1 0 0))) (graphF 0 4 1)))
  obtain ⟨T,hT⟩ := z.separation p (push G (push A (fun _ => y))) I
  simp only [p,exH,bothH,memH,allH,impH,graphH z,push] at hT
  have ti : M.sub T I := fun t ht => ((hT t).mp ht).1
  have cl (t : M.obj) (ht : M.mem t T) : M.mem (M.app g t) T := by
    obtain ⟨it,k,hk,hka,ky⟩ := (hT t).mp ht
    obtain ⟨v,hv,ev⟩ := gc _ hk
    have vm := (ag.2.2 _ hv).1
    have km := (ag.2.2 _ hk).1
    refine (hT _).mpr ⟨(gm.2 _ it).1,v,hv,fun i h => ?_,?_⟩
    · apply (z.graph_iff vm (ha i h)).mpr
      rw [ev _ (ha _ h),z.app_eq km (hka _ h),fix _ h]
    · apply (z.graph_iff vm (gm.2 _ hx).1).mpr
      change M.app v y = _
      rw [ev y (gm.2 _ hx).1,z.app_eq km ky]
  obtain ⟨u,hu,eu⟩ := z.restrict gm ti cl
  have iu : M.InjOn u T := by
    intro i j it jt e
    rw [eu _ it,eu _ jt] at e
    exact gi _ _ (ti _ it) (ti _ jt) e
  obtain ⟨d,hd,ed⟩ := ag.2.1
  have dm := (ag.2.2 _ hd).1
  have yi := (gm.2 _ hx).1
  have yt : M.mem y T := (hT y).mpr ⟨yi,d,hd,
    fun i h => (z.graph_iff dm (ha i h)).mpr (ed i (ha i h)),
    (z.graph_iff dm yi).mpr (ed _ yi)⟩
  obtain ⟨t,ht,e⟩ := z.pigeonhole hi ti u hu iu y yt
  rw [eu t ht] at e
  have tx := gi t x (ti t ht) hx e
  subst t
  obtain ⟨_,k,hk,q,w⟩ := (hT x).mp ht
  have km := (ag.2.2 k hk).1
  exact ⟨k,hk,fun i h => z.app_eq km (q i h),z.app_eq km w⟩

theorem action_inverse (hi : KF M I) (ag : action M C I a G) (hg : M.mem g G) :
    ∃ k, M.mem k G ∧
      (∀ i, M.mem i I → M.app k (M.app g i) = i) ∧
      ∀ i, M.mem i I → M.app g (M.app k i) = i := by
  let P := fun A => ∃ h, M.mem h G ∧ ∀ i, M.mem i A → M.app h (M.app g i) = i
  obtain ⟨gm,_,go,_,_⟩ := ag.2.2 _ hg
  have q : P I := by
    refine z.k_induction (P := P) hi ?_ ?_ ?_ (fun _ h => h)
    · let p := ex (both (.mem 0 2) (.all (.imp (.mem 0 2)
        (ex (both (graphF 5 1 0) (graphF 2 0 1))))))
      obtain ⟨D,h⟩ := z.separation p (push G (fun _ => g)) (M.power I)
      simp only [p,exH,bothH,memH,allH,impH,graphH z,push,z.power_spec] at h
      refine ⟨D,fun A => (h A).trans (and_congr_right fun ha =>
        exists_congr fun f => and_congr_right fun hf => ?_)⟩
      have fm := (ag.2.2 _ hf).1
      constructor
      · intro r i h'
        obtain ⟨j,u,v⟩ := r _ h'
        rw [z.app_eq gm u,z.app_eq fm v]
      · intro r i h'
        exact ⟨_,(gm.2 _ (ha i h')).2,(z.graph_iff fm (gm.2 _ (ha i h')).1).mpr (r i h')⟩
    · exact ⟨g,hg,fun i h => False.elim (z.empty_spec i h)⟩
    · rintro A x B ha ⟨h,hh,eh⟩ hx _ hb
      obtain ⟨u,hu,eu⟩ := (ag.2.2 h hh).2.2.2.2 g hg
      obtain ⟨d,hd,ed,ex'⟩ := z.fix_step hi ag ha hx hu
        (fun i ia => (eu i (ha i ia)).trans (eh i ia))
      obtain ⟨k,hk,ek⟩ := (ag.2.2 d hd).2.2.2.2 h hh
      refine ⟨k,hk,fun i ib => ?_⟩
      rcases (hb i).mp ib with ia|e
      · rw [ek _ (gm.2 _ (ha _ ia)).1,eh i ia,ed _ ia]
      · subst i
        rw [ek _ (gm.2 _ hx).1,← eu x hx,ex']
  obtain ⟨k,hk,h⟩ := q
  refine ⟨k,hk,h,fun i hi' => ?_⟩
  obtain ⟨j,hj,rfl⟩ := go i hi'
  rw [h _ hj]

omit z in
theorem orbit_self {u o : M.obj} (ag : action M C I a G)
    (hu : tuple M C I u) (ho : orbit M C I G u o) : M.mem u o := by
  obtain ⟨d,hd,e⟩ := ag.2.1
  exact (ho _).mpr ⟨hu,d,hd,fun i h => congrArg (M.app u) (e i h).symm⟩

theorem orbit_change {u v o : M.obj} (hi : KF M I) (ag : action M C I a G)
    (ho : orbit M C I G u o) (hv : M.mem v o) : orbit M C I G v o := by
  obtain ⟨_,d,hd,e⟩ := (ho v).mp hv
  obtain ⟨k,hk,_,ek⟩ := z.action_inverse hi ag hd
  intro w
  rw [ho]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨g,hg,r⟩
    obtain ⟨f,hf,q⟩ := (ag.2.2 _ hk).2.2.2.2 g hg
    refine ⟨f,hf,fun i h => ?_⟩
    rw [e _ ((ag.2.2 _ hf).1.2 _ h).1,q _ h,ek _ ((ag.2.2 _ hg).1.2 _ h).1,r _ h]
  · rintro ⟨g,hg,r⟩
    obtain ⟨f,hf,q⟩ := (ag.2.2 _ hd).2.2.2.2 g hg
    refine ⟨f,hf,fun i h => ?_⟩
    rw [r _ h,e _ ((ag.2.2 _ hg).1.2 _ h).1,q _ h]
end ZF
#print axioms ZF.action_inverse
#print axioms ZF.orbit_change
end IU874
