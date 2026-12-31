import MartinLR.Transfer.Clock

/-! The same computed cutoff works for almost every tape; the
exceptional set depends only on the base oracle and that cutoff. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Settling
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

variable {k : Fn M} {I J S' T : Γ → N M} {R : Γ → Real M}

def rise (x : Real M) (n s : N M) (r : Real M) :=
  ∃ i, i<pow n ∧ ∃ t, s≤t ∧ drift x n i s t r

theorem driftD (x : Real M) (n : Num A I) (i : Num A J) (s : Num A S')
    (t : Num A T) (r : RV A R) : D A (fun z => drift x (I z) (J z) (S' z) (T z) (R z)) :=
  (crossD x n i t r).and (crossD x n i s r).neg

theorem laterD (x : Real M) (n : Num A I) (i : Num A J) (s : Num A S')
    (r : RV A R) : D A (fun z => ∃ t, S' z≤t ∧ drift x (I z) (J z) (S' z) t (R z)) := by
  let t := Num.norm (V.last A)
  exact D.exN ((s.up.le t).and (driftD x n.up i.up s.up t r.up))

theorem riseD (x : Real M) (n : Num A I) (s : Num A S') (r : RV A R) :
    D A (fun z => rise x (I z) (S' z) (R z)) := by
  let i := Num.norm (V.last A)
  exact D.exN ((i.lt (Energy.powD n.up)).and (laterD x n.up i s.up r.up))

theorem rise_cost (a : ready x n s) : Thin (rise x n s) (ev n) := by
  let P := fun i r => ∃ t, s≤t ∧ drift x n i s t r
  have d : ChoiceDef M P := fun i r => laterD _ (Num.const _) i (Num.const _) r
  apply (Defects.segment_price d n (ev n) 0 _).sub
  · rintro r ⟨i,h,b⟩
    exact ⟨i,zle i,by rw [←plus_eq,zp]; exact h,b⟩
  intro i _ b
  rw [←plus_eq,zp] at b
  let Q := fun t => drift x n i s (plus s t)
  have q : ChoiceDef M Q := fun t r =>
    driftD x (Num.const _) (Num.const _) (Num.const _) ((Num.const _).add t) r
  have l : nested Q := fun {_ _} h r y =>
    ⟨up _ _ _ _ _ (ll a.1 (leP _ _)) (monoR _ h) r y.1,y.2⟩
  apply (union_price q l (fun u => (driftL _ _ _ (leP s u)).overt)
    (fun u => drift_cost a.1 (leP s u) (a.2 i b))).sub
  rintro r ⟨t,v,z⟩
  obtain ⟨j,rfl⟩ := apart v
  exact ⟨j,z⟩

def late (x : Real M) (k : Fn M) (r : Real M) :=
  ∀ b, ∃ n, b<n ∧ rise x n (k n) r

theorem late_cost (ad : AD M) (u : Inside k) (a : ∀ n, ready x n (k n)) (j : N M) :
    Thin (late x k) j :=
  (Energy.past_budget (P:=fun n => rise x n (k n)) ad
    (fun n r => riseD x n ((FnV.fixed u).call n) r)
    (fun n => rise_cost (a n)) j).sub (fun _ b => b j)

theorem correct (a : ready x n s) (u : Minimum (join x r) m)
    (z : ¬rise x n s r) : rough (join x r) n s = rank m n := by
  have p := approximation u
  apply anti (rank_before a.1 ((p.best _).le (fun b => u.1 (stage_open _ b))))
  apply (total _ _).resolve_right
  intro l
  obtain ⟨b,_,t⟩ := p.stable n
  refine z ⟨_,rank_bound _ _,plus b s,leQ _ _,?_,ir _⟩
  unfold Cross rough
  rwa [←rank_agree (t _ (leP b s))]

/-- No stream, representative, or program was chosen before k. -/
theorem simultaneous (ad : AD M) (x : Real M) :
    ∃ k : Fn M, Computes (bit (jump x)) k ∧ (∀ n, n≤k n) ∧
      (∀ j, Thin (late x k) j) ∧ ∀ r, ¬late x k r →
        ∀ m O, Minimum (join x r) m → TLe (join x r) O → MartinLof O m →
          ∀ P : N M → N M → Prop, Check (bit O) (fun t => P (lo t) (hi t)) →
            (∀ n s t, P n s → P n t → s=t) →
            ∃ b, ∀ n s, b≤n → P n s → s<k n := by
  obtain ⟨f,u,a⟩ := clock x
  refine ⟨f,u,fun n => (a n).1,late_cost ad u.1 a,?_⟩
  intro r w m O p t g P l q
  apply before_clock t l q g p (fun n => (a n).1)
  apply Classical.byContradiction
  intro v
  apply w
  intro b
  apply Classical.byContradiction
  intro e
  exact v ⟨S b,fun n h => correct (a n) p (fun z => e ⟨n,Sle.mp h,z⟩)⟩

end Settling
end MartinLR.Transfer

