import IU13BGroundElementary

namespace IU13B1.Ground
open IU16410 IU16410.ZFCModel IU13B1.Large
variable {M : ZFCModel.{0}}
set_option maxHeartbeats 1300000

theorem bTrans (M : ZFCModel.{0}) (a : ℕ) :
    Both M (fun s => M.isTrans (s a))
      (fun s => (hull M).isTrans (s a)) := by
  unfold Sets.isTrans
  b1hull


theorem bOrd (M : ZFCModel.{0}) (a : ℕ) :
    Both M (fun s => M.Ordinal (s a))
      (fun s => (hull M).Ordinal (s a)) := by
  unfold Sets.Ordinal Sets.isTrans
  b1hull


def LevelsRel (M : ZFCModel.{0}) (θ H : M.obj) :=
  ∃ d B, d = M.succ θ ∧ M.Map H d B ∧ ∀ a Y, M.mem a d → M.atPair H a Y →
    ∀ x, M.mem x Y ↔ ∃ b Z, M.mem b a ∧ M.atPair H b Z ∧ M.sub x Z

theorem levels_iff {θ H : M.obj} (o : M.Ordinal θ) : LevelsRel M θ H ↔ levels M θ H := by
  constructor
  · rintro ⟨_,B,rfl,m,h⟩
    refine ⟨⟨_,m⟩,fun a ha x => (h _ _ ha (m.2 _ ha).2 _).trans ?_⟩
    constructor
    · rintro ⟨b,Z,hb,p,s⟩
      exact ⟨b,hb,by rwa [map_at m p]⟩
    rintro ⟨b,hb,s⟩
    exact ⟨b,_,hb,(m.2 _ (below_top (below_le o ha hb))).2,s⟩
  rintro ⟨⟨B,m⟩,v⟩
  refine ⟨_,_,rfl,m,fun a Y ha p x => ?_⟩
  rw [←map_at m p,v a ha]
  constructor
  · rintro ⟨b,hb,s⟩
    exact ⟨b,_,hb,(m.2 _ (below_top (below_le o ha hb))).2,s⟩
  rintro ⟨b,Z,hb,p,s⟩
  exact ⟨b,hb,by rwa [map_at m p]⟩

theorem bLevels (M : ZFCModel.{0}) (a H : ℕ) :
    Both M (fun s => LevelsRel M (s a) (s H))
      (fun s => LevelsRel (hull M) (s a) (s H)) := by
  unfold LevelsRel
  b1hull


def StrongRel (M : ZFCModel.{0}) (o δ A κ l : M.obj) :=
  ∀ θ, M.Ordinal θ → M.mem δ θ → ∃ H N j X Y K R,
    LevelsRel M θ H ∧ M.isTrans N ∧ M.atPair H θ X ∧ M.atPair H l Y ∧
    ElemRel M o X N j ∧ M.mem A X ∧ M.mem κ X ∧
    (∀ i, M.mem i κ → M.atPair j i i) ∧ M.atPair j κ K ∧ M.mem l K ∧
    M.sub Y N ∧ M.atPair j A R ∧ ∀ x, M.mem x Y → (M.mem x A ↔ M.mem x R)

theorem strong_iff {δ A κ l : M.obj} (lt : M.mem l δ) :
    StrongRel M M.omega δ A κ l ↔ Strength M δ A κ l := by
  constructor
  · intro t θ o d
    obtain ⟨H,N,j,X,Y,K,R,v,n,hx,hy,e,a,k,f,u,m,s,w,p⟩ := t θ o d
    have lv := (levels_iff o).mp v
    have ej := (elem_iff ..).mp e
    obtain ⟨_,g⟩ := lv.1
    refine ⟨H,N,j,lv,n,?_⟩
    rw [map_at g hx,map_at g hy,map_at ej.1 u,map_at ej.1 w]
    exact ⟨ej,a,k,fun i hi => map_at ej.1 (f i hi),m,s,p⟩
  intro t θ o d
  obtain ⟨H,N,j,v,n,e,a,k,f,m,s,p⟩ := t θ o d
  obtain ⟨_,g⟩ := v.1
  refine ⟨H,N,j,_,_,_,_,(levels_iff o).mpr v,n,(g.2 _ (at_top M θ)).2,
    (g.2 _ (below_top (o.1 _ d _ lt))).2,(elem_iff ..).mpr e,a,k,?_,(e.1.2 _ k).2,m,
    s,(e.1.2 _ a).2,p⟩
  intro i hi
  have r := (e.1.2 _ (v.trans o (at_top M θ) _ k _ hi)).2
  rwa [f i hi] at r

theorem bStrength (M : ZFCModel.{0}) (o d A k l : ℕ) :
    Both M (fun s => StrongRel M (s o) (s d) (s A) (s k) (s l))
      (fun s => StrongRel (hull M) (s o) (s d) (s A) (s k) (s l)) := by
  unfold StrongRel
  repeat first | apply bOrd | apply bLevels | apply bElemRel | apply bTrans | apply Both.subset |
    apply Both.atom | apply Both.pair | apply Both.conj | apply Both.iff | apply Both.imp |
    apply Both.some | apply Both.every



end IU13B1.Ground
