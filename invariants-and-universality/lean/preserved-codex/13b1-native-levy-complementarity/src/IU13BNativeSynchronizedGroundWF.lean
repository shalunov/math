import IU13BNativePackedChainBranch
import RelayLimitDescendingWitnessNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge
open IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

def PairField (M : ZFCModel.{0}) (isRight : Bool) (s a : M.obj) :=
  ∃ b, s = if isRight then M.ordered b a else M.ordered a b

private theorem pair_field_code (M : ZFCModel.{0}) (isRight : Bool) (s a : Nat) :
    M.D (fun i => PairField M isRight (i s) (i a)) := by
  cases isRight <;> simp only [PairField,Bool.false_eq_true,↓reduceIte] <;> sets16410

private theorem synchronized_field_map {S H T U : M.obj} (s : M.Map S M.omega H)
    (n : ∀ x, M.mem x H ↔ SynchronizedNode M T U x) (right : Bool) :
    ∃ F, M.Map F M.omega (if right then U else T) ∧
      ∀ i, M.mem i M.omega → PairField M right (M.app S i) (M.app F i) := by
  let B := if right then U else T
  obtain ⟨F,f⟩ := M.relate M.omega B (M.env S)
    (fun a => ∃ x, M.atPair (a 2) (a 0) x ∧ PairField M right x (a 1))
    (by apply D.some
        apply D.both
        · sets16410
        exact pair_field_code M right 0 2)
  change M.Rel M.omega B F (fun i a => ∃ x, M.atPair S i x ∧ PairField M right x a) at f
  obtain ⟨fm,read⟩ := f.map (by
    intro i iw
    obtain ⟨p,q,pt,qu,eq,_,_,_⟩ := (n _).mp (s.2 _ iw).1
    cases right
    · refine ⟨p.code,pt,⟨_,(s.2 _ iw).2,q.code,eq⟩,?_⟩
      rintro a _ ⟨x,sx,b,xb⟩
      rw [←map_at s sx,eq] at xb
      exact (ordered_inj (M := M) xb).1.symm
    · refine ⟨q.code,qu,⟨_,(s.2 _ iw).2,p.code,eq⟩,?_⟩
      rintro a _ ⟨x,sx,b,xb⟩
      rw [←map_at s sx,eq] at xb
      exact (ordered_inj (M := M) xb).2.symm)
  refine ⟨F,fm,?_⟩
  intro i iw
  obtain ⟨x,sx,rx⟩ := read i iw
  exact (map_at s sx) ▸ rx

theorem actual_synchronized_field_maps {S H T U : M.obj} (s : M.Map S M.omega H)
    (n : ∀ x, M.mem x H ↔ SynchronizedNode M T U x) :
    ∃ L R, M.Map L M.omega T ∧ M.Map R M.omega U ∧
      ∀ i, M.mem i M.omega → M.app S i = M.ordered (M.app L i) (M.app R i) := by
  obtain ⟨L,lm,lr⟩ := synchronized_field_map s n false
  obtain ⟨R,rm,rr⟩ := synchronized_field_map s n true
  refine ⟨L,R,lm,rm,?_⟩
  intro i iw
  obtain ⟨u,a⟩ := lr _ iw
  obtain ⟨v,b⟩ := rr _ iw
  exact (ordered_inj (M := M) (a.symm.trans b)).2 ▸ a

theorem actual_synchronized_descent_branches {H D S T U κ R : M.obj}
    (h : ∀ w, M.mem w H ↔ SynchronizedNode M T U w)
    (r : M.Rel H H R (SynchronizedNext M))
    (sub : M.sub D H) (sm : M.Map S M.omega D)
    (rd : ∀ i, M.mem i M.omega → M.atPair R (M.app S (M.succ i)) (M.app S i))
    (tx : PackedTracks M κ T) (ux : PackedTracks M κ U)
    (tc : PackedClosedUnderCuts M T) (uc : PackedClosedUnderCuts M U) :
    ∃ l p, real M l ∧ real M p ∧ PackedGameBranch M κ T l p ∧ PackedGameBranch M κ U l p := by
  have sm' : M.Map S M.omega H := ⟨sm.1,fun i iw => ⟨sub _ (sm.2 _ iw).1,(sm.2 _ iw).2⟩⟩
  obtain ⟨F,G,fm,gm,read⟩ := actual_synchronized_field_maps sm' h
  have step i (iw : M.mem i M.omega) :
      PackedCodedNext M (M.app F i) (M.app F (M.succ i)) ∧
      PackedCodedNext M (M.app G i) (M.app G (M.succ i)) := by
    have jw := M.laws.infinity.1.2 _ iw
    have hh := (r.2 _ _ (sm'.2 _ jw).1 (sm'.2 _ iw).1).mp (rd _ iw)
    rw [read _ iw,read _ jw] at hh
    obtain ⟨a,b,c,d,ab,cd,ac,bd⟩ := hh
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ab
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) cd
    exact ⟨ac,bd⟩
  obtain ⟨l,p,z,a,x,f,first⟩ := actual_fused_packed_chain fm tx (fun i iw => (step _ iw).1)
  obtain ⟨l',p',z',a',x',f',second⟩ := actual_fused_packed_chain gm ux (fun i iw => (step _ iw).2)
  have agree (i) (iw : M.mem i M.omega) (u v : PackedTrack M)
      (us : u.code = M.app F i) (vs : v.code = M.app G i) :
      u.n = v.n ∧ u.l = v.l ∧ u.r = v.r := by
    obtain ⟨a,b,_,_,eq,elt,els,ert⟩ := (h _).mp (sm'.2 _ iw).1
    rw [read _ iw,←us,←vs] at eq
    obtain ⟨ea,eb⟩ := ordered_inj (M := M) eq
    have e := PackedTrack.code_inj ea
    have f' := PackedTrack.code_inj eb
    exact e.symm ▸ f'.symm ▸ ⟨elt,els,ert⟩
  have lr := first.1
  have l'r := second.1
  have pr := first.2.1
  have p'r := second.2.1
  have both : l = l' ∧ p = p' := by
    obtain ⟨_,_,_,_,_,_,d,dm,di,fr⟩ := first
    obtain ⟨_,_,_,_,_,_,_,_,_,gr⟩ := second
    have equal (k) (kw : M.mem k M.omega) :
        (M.mem k l ↔ M.mem k l') ∧ (M.mem k p ↔ M.mem k p') := by
      obtain ⟨i,iw,ki⟩ := native_omega_strict_cofinal dm di k kw
      obtain ⟨p₁,p₁f,p₁d,p₁l,p₁r,_⟩ := fr _ iw
      obtain ⟨p₂,p₂f,_,p₂l,p₂r,_⟩ := gr _ iw
      obtain ⟨elm,ell,elr⟩ := agree _ iw _ _ p₁f p₂f
      have kt : M.mem k p₁.n := p₁d.symm ▸ ki
      have ku : M.mem k p₂.n := elm ▸ kt
      exact ⟨(p₁l.2 _ kt).symm.trans (ell.symm ▸ p₂l.2 _ ku),
        (p₁r.2 _ kt).symm.trans (elr.symm ▸ p₂r.2 _ ku)⟩
    exact ⟨real_ext lr l'r (fun k kw => (equal _ kw).1),
      real_ext pr p'r (fun k kw => (equal _ kw).2)⟩
  exact ⟨l,p,first.1,first.2.1,fused_packed_is_branch fm tc first,
    both.1.symm ▸ both.2.symm ▸ fused_packed_is_branch gm uc second⟩

/-- No actual common displayed pair of reals projects through both
typed old trees, hence the literal synchronized relation is internally
well-founded even when its ordinal tape alphabet is uncountable. -/
theorem actual_synchronized_wf {H T U κ R : M.obj}
    (h : ∀ w, M.mem w H ↔ SynchronizedNode M T U w)
    (r : M.Rel H H R (SynchronizedNext M))
    (tx : PackedTracks M κ T) (ux : PackedTracks M κ U)
    (tc : PackedClosedUnderCuts M T) (uc : PackedClosedUnderCuts M U)
    (no : ∀ l p, real M l → real M p →
      ¬(PackedGameBranch M κ T l p ∧ PackedGameBranch M κ U l p)) :
    InternallyWellFounded M H R := by
  by_contra bad
  obtain ⟨D,S,sh,sm,step⟩ := internal_descending_sequence bad
  obtain ⟨l,p,lr,pr,tl,ul⟩ := actual_synchronized_descent_branches h r sh sm step tx ux tc uc
  exact no _ _ lr pr ⟨tl,ul⟩

end IU13B1.NativeProjection

