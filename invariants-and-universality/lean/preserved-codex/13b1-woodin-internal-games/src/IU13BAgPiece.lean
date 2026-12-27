import IU13BRankAgreement
import IU13BDyDescent

/-! The closed-piece input to the two internal agreement principles.
The domain, function, tape set, continuous map and uncountable set of
coincidences all belong to M. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel Line.Dyad
universe u
variable {M : ZFCModel.{u}} {T X D f g Y A p : M.obj}

def PieceAgreement (M : ZFCModel.{u}) (T : M.obj) :=
  ∀ D, M.sub D (M.power M.omega) → M.Equinum D M.omegaOne →
    ∀ f, M.Map f D (M.power M.omega) →
      ∃ K H Y, Closed M (M.power M.omega) T K ∧
        Continuous M (M.power M.omega) T H ∧
        (∀ x, M.mem x K → Eventually M M.omega x → M.app H x = M.empty) ∧
        (∀ x, M.mem x Y → M.mem x D ∧ M.mem x K ∧ M.app H x = M.app f x) ∧
        ¬M.AtMost Y M.omega

theorem coincidence_set (sub : M.sub D X) (m : M.Map f D X) (n : M.Map g X X) :
    ∃ E, ∀ x, M.mem x E ↔ M.mem x D ∧ M.app g x = M.app f x := by
  obtain ⟨E,t⟩ := M.cut D (push g (M.env f))
    (fun s => ∃ y, M.atPair (s 1) (s 0) y ∧ M.atPair (s 2) (s 0) y) (by int16410)
  change ∀ x, M.mem x E ↔ M.mem x D ∧ ∃ y, M.atPair g x y ∧ M.atPair f x y at t
  refine ⟨E,fun x => (t x).trans (and_congr_right fun hx => ?_)⟩
  constructor
  · rintro ⟨y,a,b⟩
    exact (map_at n a).trans (map_at m b).symm
  · intro e
    exact ⟨_,(n.2 _ (sub _ hx)).2,by rw [e]; exact (m.2 _ hx).2⟩

theorem large_by_injection (map : M.Map p A D) (inj : M.InjOn p A)
    (sub : M.sub Y A) (big : ¬ M.AtMost Y M.omega)
    {E : M.obj} (image : ∀ x, M.mem x Y → M.mem (M.app p x) E) :
    ¬ M.AtMost E M.omega := by
  obtain ⟨r,m,d⟩ := Wadge.restrict_map map sub
  have e (x) (h : M.mem x Y) : M.app r x = M.app p x :=
    (map_at map (d _ (m.2 _ h).2)).symm
  intro small
  apply big
  refine ZFCModel.trans ⟨r,⟨m.1,?_⟩,?_⟩ small
  · intro x hx
    exact ⟨by rw [e _ hx]; exact image _ hx,(m.2 _ hx).2⟩
  · intro x y hx hy k
    exact inj _ _ (sub _ hx) (sub _ hy) ((e _ hx).symm.trans (k.trans (e _ hy)))

theorem PieceAgreement.cantor (piece : PieceAgreement M T) :
    Agreement M (M.power M.omega) T := by
  intro D sub size f m
  obtain ⟨_,H,Y,_,cont,_,agree,big⟩ := piece D sub size f m
  obtain ⟨E,c⟩ := coincidence_set sub m cont.1
  refine ⟨H,E,cont,c,fun small => big (ZFCModel.trans (sub_bound ?_) small)⟩
  intro x hx
  obtain ⟨a,_,e⟩ := agree x hx
  exact (c _).mpr ⟨a,e⟩

end IU13B.ModelBT.Wadge.Rank
