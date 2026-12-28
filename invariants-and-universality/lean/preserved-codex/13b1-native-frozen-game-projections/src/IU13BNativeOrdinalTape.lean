import IU13BProjectionDescent

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

open IU16410 IU16410.ZFCModel
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank
open IU13B1.Projection IU13B.ModelBT.Wadge.Rank.Height

namespace IU13B1.NativeProjection

variable {M : ZFCModel.{0}} {F d x κ f n g : M.obj}

def RankWindow (M : ZFCModel.{0}) (F d x κ n g : M.obj) :=
  M.Map g n κ ∧ ∀ s t i j, M.mem s F → M.mem t F → M.atPair d s i →
    M.atPair d t j → M.mem i n → M.mem j n → M.mem i x → M.mem j x →
    child M M.omega s t → M.mem (M.app g j) (M.app g i)

def RankTape (M : ZFCModel.{0}) (F d x κ f : M.obj) :=
  M.Map f M.omega κ ∧ ∀ n, M.mem n M.omega →
    ∃ g, RankWindow M F d x κ n g ∧ M.sub g f

theorem rankTape_of_falling (dmap : M.Map d F M.omega)
    (dinj : M.InjOn d F) (donto : M.Onto d F M.omega)
    (h : Falling M F d x κ f) : ∃ r, RankTape M F d x κ r := by
  obtain ⟨q,qr⟩ := M.relate M.omega κ (push d (M.env f))
    (fun s => ∃ t, M.atPair (s 2) t (s 0) ∧ M.atPair (s 3) t (s 1)) (by sets16410)
  change M.Rel M.omega κ q (fun i a => ∃ t, M.atPair d t i ∧ M.atPair f t a) at qr
  obtain ⟨r,rm,read⟩ := select qr (by
    intro i hi
    obtain ⟨t,ht,k⟩ := donto i hi
    exact ⟨_,(h.1.2 _ ht).1,_,k ▸ (dmap.2 _ ht).2,(h.1.2 _ ht).2⟩)
  have same (s i) (hs : M.mem s F) (hp : M.atPair d s i) :
      M.app r i = M.app f s := by
    obtain ⟨t,a,b⟩ := read i (pair_domain dmap hp).2
    have eq : s = t := dinj s t hs (pair_domain dmap a).1
      ((map_at dmap hp).trans (map_at dmap a).symm)
    exact eq ▸ (map_at h.1 b).symm
  refine ⟨r,rm,?_⟩
  intro n hn
  obtain ⟨g,gm,sub⟩ := restrict_map rm (M.omega_ord.1 _ hn)
  have eq (i) (hi : M.mem i n) : M.app g i = M.app r i :=
    (map_at rm (sub _ (gm.2 _ hi).2)).symm
  refine ⟨g,⟨gm,?_⟩,sub⟩
  intro s t i j hs ht a b hi hj xi xj c
  rw [eq _ hj,eq _ hi,same _ _ ht b,same _ _ hs a]
  exact h.2 _ _ hs ht ⟨i,a,xi⟩ ⟨j,b,xj⟩ c

theorem falling_of_rankTape (dmap : M.Map d F M.omega)
    (h : RankTape M F d x κ f) : ∃ r, Falling M F d x κ r := by
  obtain ⟨q,qr⟩ := M.relate F κ (push d (M.env f))
    (fun s => ∃ i, M.atPair (s 2) (s 0) i ∧ M.atPair (s 3) i (s 1)) (by sets16410)
  change M.Rel F κ q (fun s a => ∃ i, M.atPair d s i ∧ M.atPair f i a) at qr
  obtain ⟨r,rm,read⟩ := select qr (by
    intro s hs
    obtain ⟨hi,p⟩ := dmap.2 s hs
    exact ⟨_,(h.1.2 _ hi).1,_,p,(h.1.2 _ hi).2⟩)
  have same (s i) (hs : M.mem s F) (hp : M.atPair d s i) :
      M.app r s = M.app f i := by
    obtain ⟨j,a,b⟩ := read s hs
    exact (map_at h.1 b).symm.trans (congrArg (M.app f)
      ((map_at dmap a).symm.trans (map_at dmap hp)))
  refine ⟨r,rm,?_⟩
  rintro s t hs ht ⟨i,di,xi⟩ ⟨j,dj,xj⟩ c
  have hi := (pair_domain dmap di).2
  have hj := (pair_domain dmap dj).2
  have bounded : ∃ n, M.mem n M.omega ∧ M.mem i n ∧ M.mem j n := by
    rcases M.omega_ord.2.2 _ _ hi hj with e|e|e
    · exact ⟨M.succ i,M.laws.infinity.1.2 _ hi,(M.mem_succ _ _).mpr (.inr rfl),
        (M.mem_succ _ _).mpr (.inr e.symm)⟩
    · exact ⟨M.succ j,M.laws.infinity.1.2 _ hj,(M.mem_succ _ _).mpr (.inl e),
        (M.mem_succ _ _).mpr (.inr rfl)⟩
    · exact ⟨M.succ i,M.laws.infinity.1.2 _ hi,(M.mem_succ _ _).mpr (.inr rfl),
        (M.mem_succ _ _).mpr (.inl e)⟩
  obtain ⟨n,hn,ni,nj⟩ := bounded
  obtain ⟨g,gw,sub⟩ := h.2 _ hn
  have eq (i) (hi : M.mem i n) : M.app g i = M.app f i :=
    (map_at h.1 (sub _ (gw.1.2 _ hi).2)).symm
  rw [same _ _ ht dj,same _ _ hs di,←eq _ nj,←eq _ ni]
  exact gw.2 _ _ _ _ hs ht di dj ni nj xi xj c

theorem rankTape_iff (w : words M F) (dmap : M.Map d F M.omega)
    (dinj : M.InjOn d F) (donto : M.Onto d F M.omega)
    {W : M.obj} (wf : WF M F d W) (hx : real M x) :
    M.mem x W ↔ valid M F d x ∧ ∃ f, RankTape M F d x M.omegaOne f := by
  rw [ranked_iff w dmap dinj wf hx]
  exact and_congr_right fun _ =>
    ⟨fun ⟨_,h⟩ => rankTape_of_falling dmap dinj donto h,
      fun ⟨_,h⟩ => falling_of_rankTape dmap h⟩

end IU13B1.NativeProjection
