import RelayDirectLimitStageNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

def InternallyWellFounded (V : ZFCModel.{0}) (U μ : V.obj) :=
  ∀ B, V.sub B U → (∃ x, V.mem x B) →
    ∃ x, V.mem x B ∧ ∀ y, V.mem y B → ¬ V.atPair μ y x

/-- Actual in-model descending witness for failure of internal
well-foundedness, using actual Choice and the model's own omega
recursion. No replacement by external well-foundedness. -/
theorem internal_descending_sequence {U μ : V.obj}
    (bad : ¬ InternallyWellFounded V U μ) :
    ∃ B s, V.sub B U ∧ V.Map s V.omega B ∧
      ∀ n, V.mem n V.omega → V.atPair μ (V.app s (V.succ n)) (V.app s n) := by
  classical
  unfold InternallyWellFounded at bad
  push Not at bad
  obtain ⟨B,sub,⟨a,ba⟩,step⟩ := bad
  obtain ⟨R,r⟩ := V.relate B B (V.env μ)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change V.Rel B B R (fun x y => V.atPair μ y x) at r
  obtain ⟨k,m,eq⟩ := select r step
  obtain ⟨s,sm,sr⟩ := V.iterate m ba
  refine ⟨B,s,sub,sm,?_⟩
  intro n nn
  rw [V.run_eval m sm sr n nn]
  exact eq _ (sm.2 _ nn).1

theorem internal_direct_limit_descending_representatives
    {L J A P U f μ : V.obj}
    (raw : ∀ p, V.mem p P ↔ RawStagePoint V L p)
    (bound : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (fm : V.Map f P U) (onto : V.Onto f P U)
    (mem : ∀ i k x y, V.mem i V.omega → V.mem k V.omega →
      V.mem x (V.app L i) → V.mem y (V.app L k) →
      (V.atPair μ (V.app f (V.ordered i x)) (V.app f (V.ordered k y)) ↔ LimitEvent V L J false i x k y))
    (bad : ¬ InternallyWellFounded V U μ) :
    ∃ Ind Val, V.Map Ind V.omega V.omega ∧ V.Map Val V.omega A ∧
      (∀ n, V.mem n V.omega → V.mem (V.app Val n) (V.app L (V.app Ind n))) ∧
      ∀ n, V.mem n V.omega → LimitEvent V L J false
        (V.app Ind (V.succ n)) (V.app Val (V.succ n)) (V.app Ind n) (V.app Val n) := by
  obtain ⟨B,s,sub,sm,desc⟩ := internal_descending_sequence bad
  obtain ⟨R,r⟩ := V.relate V.omega P (push s (V.env f))
    (fun q => ∃ u, V.atPair (q 2) (q 0) u ∧ V.atPair (q 3) (q 1) u) (by sets16410)
  change V.Rel V.omega P R (fun i p => ∃ u, V.atPair s i u ∧ V.atPair f p u) at r
  obtain ⟨T,tm,tt⟩ := select r (by
    intro i iw
    have sr := sm.2 _ iw
    obtain ⟨p,pp,fpu⟩ := onto _ (sub _ sr.1)
    exact ⟨p,pp,_,sr.2,fpu ▸ (fm.2 _ pp).2⟩)
  obtain ⟨Ind,ir⟩ := V.relate V.omega V.omega (V.env T)
    (fun q => ∃ p x, V.atPair (q 2) (q 0) p ∧ p = V.ordered (q 1) x) (by sets16410)
  change V.Rel V.omega V.omega Ind (fun i j => ∃ p x, V.atPair T i p ∧ p = V.ordered j x) at ir
  obtain ⟨im,ij⟩ := ir.map (by
    intro i iw
    obtain ⟨j,x,jw,xj,px⟩ := (raw _).mp (tm.2 _ iw).1
    refine ⟨j,jw,⟨_,x,(tm.2 _ iw).2,px⟩,?_⟩
    rintro k _ ⟨p,y,ti,py⟩
    rw [← map_at tm ti,px] at py
    exact (ordered_inj (M := V) py).1.symm)
  obtain ⟨Val,vr⟩ := V.relate V.omega A (push T (V.env Ind))
    (fun q => ∃ p j, V.atPair (q 2) (q 0) p ∧ V.atPair (q 3) (q 0) j ∧
      p = V.ordered j (q 1)) (by sets16410)
  change V.Rel V.omega A Val (fun i x => ∃ p j, V.atPair T i p ∧ V.atPair Ind i j ∧
    p = V.ordered j x) at vr
  obtain ⟨vm,vi⟩ := vr.map (by
    intro i iw
    obtain ⟨j,x,jw,xj,px⟩ := (raw _).mp (tm.2 _ iw).1
    obtain ⟨p,y,ti,eq⟩ := ij _ iw
    rw [← map_at tm ti,px] at eq
    have ji := (ordered_inj (M := V) eq).1
    refine ⟨x,bound _ jw _ xj,⟨_,_,(tm.2 _ iw).2,ji.symm ▸ (im.2 _ iw).2,px⟩,?_⟩
    rintro y _ ⟨q,k,tq,ik,qy⟩
    rw [← map_at tm tq,← map_at im ik,← ji,px] at qy
    exact (ordered_inj (M := V) qy).2.symm)
  have shape i (iw : V.mem i V.omega) : V.app T i = V.ordered (V.app Ind i) (V.app Val i) := by
    obtain ⟨p,j,tp,ij,eq⟩ := vi _ iw
    rw [← map_at tm tp,← map_at im ij] at eq
    exact eq
  have loc i (iw : V.mem i V.omega) : V.mem (V.app Val i) (V.app L (V.app Ind i)) := by
    obtain ⟨n,x,nw,xn,shape₀⟩ := (raw _).mp (tm.2 _ iw).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ((shape i iw).symm.trans shape₀)
    exact xn
  have value i (iw : V.mem i V.omega) : V.app f (V.ordered (V.app Ind i) (V.app Val i)) = V.app s i := by
    obtain ⟨u,su,fu⟩ := tt _ iw
    rw [← shape _ iw]
    exact (map_at fm fu).trans (map_at sm su).symm
  refine ⟨Ind,Val,im,vm,loc,?_⟩
  intro i iw
  have si := V.laws.infinity.1.2 _ iw
  apply (mem _ _ _ _ (im.2 _ si).1 (im.2 _ iw).1 (loc _ si) (loc _ iw)).mp
  rw [value _ si,value _ iw]
  exact desc _ iw

end IU13B2.Dyadic.InternalTree.Loom
