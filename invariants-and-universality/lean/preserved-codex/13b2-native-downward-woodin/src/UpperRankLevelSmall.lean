import UpperRankMapImage
set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H a : M.obj}

private theorem level_small_step (h : Inaccessible M κ) (v : levels M κ H)
    (ha : M.mem a κ)
    (prev : ∀ i, M.mem i a → Small M κ (M.app H i)) :
    Small M κ (M.app H a) := by
  obtain ⟨W,mH⟩ := v.1
  have mka (i) (hi : M.mem i a) : M.mem i (M.succ κ) :=
    below_top (h.1.1.1 _ ha _ hi)
  obtain ⟨R,r⟩ := M.relate a κ (M.env H)
    (fun s => ∃ Y P, M.atPair (s 2) (s 0) Y ∧
      (∀ z, M.mem z P ↔ M.sub z Y) ∧ M.AtMost P (s 1))
    (by sets16410)
  change M.Rel a κ R (fun i b => ∃ Y P, M.atPair H i Y ∧
    (∀ z, M.mem z P ↔ M.sub z Y) ∧ M.AtMost P b) at r
  obtain ⟨f,mf,fs⟩ := select r (fun i hi => by
    obtain ⟨b,hb,bnd⟩ := h.powers (prev i hi)
    exact ⟨b,hb,_,_,(mH.2 _ (mka _ hi)).2,M.laws.power_spec _,bnd⟩)
  have smA : Small M κ a := ⟨a,ha,M.refl_bound a⟩
  obtain ⟨b,hb,bound⟩ := small_bound h smA mf
  obtain ⟨d,hd,dc,ad,bd⟩ := common_bound h.1.1 h.2.1 smA ⟨b,hb,M.refl_bound b⟩
  let Y := M.app H a
  obtain ⟨S,q⟩ := M.relate a Y (M.env H)
    (fun s => ∃ Z, M.atPair (s 2) (s 0) Z ∧ M.sub (s 1) Z)
    (by int16410)
  change M.Rel a Y S (fun i x => ∃ Z, M.atPair H i Z ∧ M.sub x Z) at q
  refine ⟨d,hd,cover_bound (r := S) dc ad ?_ ?_⟩
  · intro x hx
    obtain ⟨i,hi,sub⟩ := (v.2 _ (below_top ha) _).mp hx
    exact ⟨i,hi,(q.2 _ _ hi hx).mpr ⟨_,(mH.2 _ (mka _ hi)).2,sub⟩⟩
  · intro i hi B eq
    obtain ⟨Z,P,p,pow,inj⟩ := fs i hi
    refine ZFCModel.trans (sub_bound (a := B) (b := P) ?_)
      (ZFCModel.trans inj (ZFCModel.trans
        (sub_bound (h.1.1.2.1 _ hb _ (bound _ hi))) bd))
    intro x hx
    obtain ⟨m,k⟩ := (eq _).mp hx
    obtain ⟨K,ka,ks⟩ := (q.2 _ _ hi m).mp k
    have e : K = Z := (map_at mH ka).symm.trans (map_at mH p)
    exact (pow x).mpr (e ▸ ks)

/-- Every actual level strictly below the original inaccessible ordinal is
internally small. The least bad level is obtained by Separation and the
model's own Foundation; no external well-foundedness is used. -/
theorem rank_level_small (h : Inaccessible M κ) (v : levels M κ H)
    (ha : M.mem a κ) : Small M κ (M.app H a) := by
  classical
  obtain ⟨W,mH⟩ := v.1
  obtain ⟨D,t⟩ := M.cut κ (push H (M.env κ))
    (fun s => ∃ Y, M.atPair (s 1) (s 0) Y ∧
      ¬ ∃ b, M.mem b (s 2) ∧ M.AtMost Y b) (by sets16410)
  change ∀ i, M.mem i D ↔ M.mem i κ ∧
    ∃ Y, M.atPair H i Y ∧ ¬ Small M κ Y at t
  have bad (i : M.obj) (hi : M.mem i κ) (no : ¬ Small M κ (M.app H i)) :
      M.mem i D := (t i).mpr ⟨hi,_,(mH.2 _ (below_top hi)).2,no⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨j,hj,first⟩ := M.laws.foundation D (nonempty_set (bad _ ha no))
  obtain ⟨jk,Y,nY,nh⟩ := (t _).mp hj
  rw [← map_at mH nY] at nh
  apply nh (level_small_step h v jk ?_)
  intro i ij
  exact Classical.byContradiction (fun ni => first _ ij (bad _ (h.1.1.1 _ jk _ ij) ni))

theorem rank_member_small (h : Inaccessible M κ) (v : levels M κ H)
    (ha : M.mem a (M.app H κ)) : Small M κ a := by
  obtain ⟨b,hb,sub⟩ := (v.2 _ (at_top _ _) _).mp ha
  exact (rank_level_small h v hb).mono (sub_bound sub)

/-- Every actual internal map whose domain belongs to the inaccessible rank
segment and whose codomain is that segment has its exact image in it. -/
theorem rank_image_closed (h : Inaccessible M κ) (v : levels M κ H)
    (ha : M.mem a (M.app H κ)) {f : M.obj} (mf : M.Map f a (M.app H κ)) :
    ∃ I, M.mem I (M.app H κ) ∧ ∀ y, M.mem y I ↔
      ∃ x, M.mem x a ∧ M.atPair f x y :=
  rank_map_image h v (rank_member_small h v ha) mf

end IU13B2.Dyadic.InternalTree.Loom

