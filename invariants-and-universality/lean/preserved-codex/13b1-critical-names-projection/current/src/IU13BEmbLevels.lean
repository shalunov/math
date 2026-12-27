import IU13BWCoherence

/-! A first-order relation records the last value of a hierarchy.
A completed history on an ordinal need not be unique as an object
with a selected range bound. Its value at each index is unique. -/
namespace IU13B1.Large.Emb.Hierarchy
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {a b H F x y D W : M.obj}

def History (M : ZFCModel.{u}) (a H : M.obj) :=
  ∃ t w, t = M.succ a ∧ M.Map H t w ∧ ∀ b z, M.atPair H b z → ∀ x,
    M.mem x z ↔ ∃ i u, M.mem i b ∧ M.atPair H i u ∧ M.sub x u

def Last (M : ZFCModel.{u}) (a x : M.obj) :=
  ∃ H, History M a H ∧ M.atPair H a x

theorem dHistory (M : ZFCModel.{u}) (i j : Nat) :
    M.D (fun s => History M (s i) (s j)) := by
  unfold History
  sets16410

theorem dLast (M : ZFCModel.{u}) (i j : Nat) :
    M.D (fun s => Last M (s i) (s j)) := by
  unfold Last
  apply D.some
  exact (dHistory M (i+1) 0).both (D.atPair M 0 (i+1) (j+1))

theorem history_iff (o : M.Ordinal a) : History M a H ↔ levels M a H := by
  constructor
  · rintro ⟨_,w,rfl,m,r⟩
    refine ⟨⟨w,m⟩,fun b lb x => (r _ _ (m.2 b lb).2 x).trans ?_⟩
    constructor
    · rintro ⟨i,u,k,e,p⟩
      exact ⟨i,k,by rwa [map_at m e]⟩
    · rintro ⟨i,k,p⟩
      exact ⟨i,_,k,(m.2 _ (below_top (below_le o lb k))).2,p⟩
  · intro h
    obtain ⟨w,m⟩ := h.1
    refine ⟨_,w,rfl,m,fun b z e x => ?_⟩
    have lb := (pair_domain m e).1
    rw [← map_at m e,h.2 b lb x]
    constructor
    · rintro ⟨i,k,p⟩
      exact ⟨i,_,k,(m.2 _ (below_top (below_le o lb k))).2,p⟩
    · rintro ⟨i,u,k,t,p⟩
      exact ⟨i,k,by rwa [map_at m t]⟩

theorem last_iff (o : M.Ordinal a) :
    Last M a x ↔ ∃ H, levels M a H ∧ M.app H a = x := by
  constructor
  · rintro ⟨H,t,k⟩
    have h := (history_iff o).mp t
    exact ⟨H,h,map_at h.1.choose_spec k⟩
  · rintro ⟨H,h,rfl⟩
    exact ⟨H,(history_iff o).mpr h,(h.1.choose_spec.2 _ (at_top _ _)).2⟩

theorem Last.only (o : M.Ordinal a) (u : Last M a x) (v : Last M a y) : x = y := by
  obtain ⟨_,h,rfl⟩ := (last_iff o).mp u
  obtain ⟨_,k,rfl⟩ := (last_iff o).mp v
  exact h.agree k o (at_top _ _) (at_top _ _)

theorem collect (o : M.Ordinal a) (ih : ∀ i, M.mem i a → ∃ x, Last M i x) :
    ∃ F W, M.Map F a W ∧ ∀ i, M.mem i a → Last M i (M.app F i) := by
  obtain ⟨φ,h⟩ := dLast M 1 0
  have e (i x : M.obj) : φ.holds M.mem (push x (push i (M.env a))) ↔ Last M i x :=
    h (push x (push i (M.env a)))
  obtain ⟨W,t⟩ := M.laws.replacement φ (M.env a) a (fun i hi => by
    obtain ⟨x,k⟩ := ih i hi
    exact ⟨x,(e i x).mpr k,fun y hy => Last.only (ord_mem o hi) ((e i y).mp hy) k⟩)
  obtain ⟨F,r⟩ := M.relate a W (M.env a) (fun s => Last M (s 0) (s 1)) (dLast M 0 1)
  change M.Rel a W F (Last M) at r
  refine ⟨F,W,r.map (fun i hi => ?_)⟩
  obtain ⟨x,k⟩ := ih i hi
  exact ⟨x,(t _).mpr ⟨_,hi,(e i x).mpr k⟩,k,fun _ _ p => Last.only (ord_mem o hi) p k⟩

theorem previous (o : M.Ordinal a) (values : ∀ i, M.mem i a → Last M i (M.app F i))
    (l : M.mem b a) (x : M.obj) :
    M.mem x (M.app F b) ↔ ∃ i, M.mem i b ∧ M.sub x (M.app F i) := by
  obtain ⟨H,h,eq⟩ := (last_iff (ord_mem o l)).mp (values b l)
  rw [← eq,h.2 _ (at_top _ _)]
  apply exists_congr
  intro i
  apply and_congr_right
  intro ib
  have ia := o.1 _ l _ ib
  obtain ⟨V,v,e⟩ := (last_iff (ord_mem o ia)).mp (values i ia)
  rw [h.agree v (ord_mem o l) (below_top ib) (at_top _ _),e]

end IU13B1.Large.Emb.Hierarchy
