import IU13BNativeOrdinalTape

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

open IU16410 IU16410.ZFCModel
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
open IU13B1.Projection

namespace IU13B1.NativeProjection

variable {M : ZFCModel.{0}} {F d x κ f n p g : M.obj}

def ValidWindow (M : ZFCModel.{0}) (F d n p : M.obj) :=
  ∀ s t i j, M.mem s F → M.mem t F → M.sub s t → M.atPair d s i →
    M.atPair d t j → M.mem i n → M.mem j n → M.mem j p → M.mem i p

def RankedNode (M : ZFCModel.{0}) (F d κ n p g : M.obj) :=
  M.mem n M.omega ∧ M.sub p n ∧ ValidWindow M F d n p ∧ RankWindow M F d p κ n g

def RankedTree (M : ZFCModel.{0}) (F d κ T : M.obj) :=
  ∀ z, M.mem z T ↔ ∃ n p g, z = M.ordered n (M.ordered p g) ∧ RankedNode M F d κ n p g

theorem exists_rankedTree (M : ZFCModel.{0}) (F d κ : M.obj) :
    ∃ T, RankedTree M F d κ T := by
  obtain ⟨P,pp⟩ := M.cartesian M.omega κ
  obtain ⟨Q,qq⟩ := M.cartesian (M.power M.omega) (M.power P)
  obtain ⟨U,uu⟩ := M.cartesian M.omega Q
  obtain ⟨T,t⟩ := M.cut U (push F (push d (push κ (M.env M.omega))))
    (fun e => ∃ n p g v, e 0 = M.ordered n v ∧ v = M.ordered p g ∧
      M.mem n (e 4) ∧ M.sub p n ∧ ValidWindow M (e 1) (e 2) n p ∧
      M.Map g n (e 3) ∧
      ∀ s t i j, M.mem s (e 1) → M.mem t (e 1) → M.atPair (e 2) s i →
        M.atPair (e 2) t j → M.mem i n → M.mem j n → M.mem i p → M.mem j p →
        child M (e 4) s t → ∀ a b, M.atPair g i a → M.atPair g j b → M.mem b a)
    (by unfold ValidWindow child; sets16410)
  refine ⟨T,fun z => (t z).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,n,p,g,v,rfl,rfl,hn,ps,vw,gm,gw⟩
    refine ⟨n,p,g,rfl,hn,ps,vw,gm,?_⟩
    intro s t i j hs ht di dj hi hj ip jp st
    exact gw _ _ _ _ hs ht di dj hi hj ip jp st _ _ (gm.2 _ hi).2 (gm.2 _ hj).2
  · rintro ⟨n,p,g,rfl,hn,ps,vw,gm,gw⟩
    have pr : M.mem p (M.power M.omega) :=
      (M.laws.power_spec _ _).mpr (fun i h => M.omega_ord.1 _ hn _ (ps _ h))
    have gp : M.mem g (M.power P) := (M.laws.power_spec _ _).mpr (fun a ha => by
      obtain ⟨i,hi,rfl⟩ := gm.1 _ ha
      exact (pp _).mpr ⟨i,M.app g i,M.omega_ord.1 _ hn _ hi,(gm.2 _ hi).1,rfl⟩)
    refine ⟨(uu _).mpr ⟨n,_,hn,(qq _).mpr ⟨p,g,pr,gp,rfl⟩,rfl⟩,
      n,p,g,_,rfl,rfl,hn,ps,vw,gm,?_⟩
    intro s t i j hs ht di dj hi hj ip jp st a b ra rb
    rw [←map_at gm ra,←map_at gm rb]
    exact gw _ _ _ _ hs ht di dj hi hj ip jp st

theorem rankedTree_at {T : M.obj} (ht : RankedTree M F d κ T) :
    M.mem (M.ordered n (M.ordered p g)) T ↔ RankedNode M F d κ n p g := by
  refine (ht _).trans ⟨?_,fun a => ⟨n,p,g,rfl,a⟩⟩
  rintro ⟨i,q,h,e,a⟩
  obtain ⟨e₁,e₂⟩ := ordered_inj (M := M) e
  obtain ⟨e₃,e₄⟩ := ordered_inj (M := M) e₂
  exact e₁.symm ▸ e₃.symm ▸ e₄.symm ▸ a

def ProjectionAt (M : ZFCModel.{0}) (κ T x : M.obj) :=
  ∃ f, M.Map f M.omega κ ∧ ∀ n, M.mem n M.omega →
    ∃ p g, M.sub p n ∧ (∀ i, M.mem i n → (M.mem i p ↔ M.mem i x)) ∧
      M.sub g f ∧ M.mem (M.ordered n (M.ordered p g)) T

theorem tree_wf_projection {W T : M.obj} (w : words M F)
    (dmap : M.Map d F M.omega) (dinj : M.InjOn d F) (donto : M.Onto d F M.omega)
    (wf : WF M F d W) (treeCode : RankedTree M F d M.omegaOne T) (hx : real M x) :
    M.mem x W ↔ ProjectionAt M M.omegaOne T x := by
  rw [rankTape_iff w dmap dinj donto wf hx]
  constructor
  · rintro ⟨v,f,fm,ff⟩
    refine ⟨f,fm,?_⟩
    intro n hn
    obtain ⟨p,hp⟩ := M.cut n (M.env x) (fun s => M.mem (s 0) (s 1)) (by sets16410)
    have sub : M.sub p n := fun i h => ((hp i).mp h).1
    have bit (i) (hi : M.mem i n) : M.mem i p ↔ M.mem i x :=
      (hp i).trans (and_iff_right hi)
    obtain ⟨g,⟨gm,gw⟩,gs⟩ := ff n hn
    refine ⟨p,g,sub,bit,gs,(rankedTree_at treeCode).mpr ⟨hn,sub,?_,gm,?_⟩⟩
    · intro s t i j hs ht st di dj hi hj h
      exact (bit _ hi).mpr (v _ _ _ _ hs ht st di dj ((bit _ hj).mp h))
    · intro s t i j hs ht di dj hi hj bi bj st
      exact gw _ _ _ _ hs ht di dj hi hj ((bit _ hi).mp bi) ((bit _ hj).mp bj) st
  · rintro ⟨f,fm,ff⟩
    refine ⟨?_,f,fm,?_⟩
    · intro s t i j hs ht st di dj bj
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
      obtain ⟨p,g,_,bit,_,tree⟩ := ff _ hn
      exact (bit _ ni).mp (((rankedTree_at treeCode).mp tree).2.2.1 _ _ _ _ hs ht st di dj
        ni nj ((bit _ nj).mpr bj))
    · intro n hn
      obtain ⟨p,g,_,bit,gs,tree⟩ := ff _ hn
      obtain ⟨_,_,_,gm,gw⟩ := (rankedTree_at treeCode).mp tree
      refine ⟨g,⟨gm,?_⟩,gs⟩
      intro s t i j hs ht di dj hi hj bi bj st
      exact gw _ _ _ _ hs ht di dj hi hj ((bit _ hi).mpr bi) ((bit _ hj).mpr bj) st

end IU13B1.NativeProjection
