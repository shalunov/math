import CohenInternal.Pull
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenInternal
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}

theorem pull_sound (u : Stages V P) (a : accepted (pull e d V P) n i s) :
    component e d V (picked P n) (S (rankCost n)) i s := by
  obtain ⟨B,q⟩ := pull_output a
  let w := lo i
  let b := hi (hi i)
  let g := lo (hi i)
  have r (v : N M) : (∃ h, trial d V (sample w) (lo w) h s) ∧
      (∃ t, P (cp n (cp w (cp g v))) t B) ∧
      (∃ h, smallStep e d V B (sample w) (S (rankCost n)) (plus b (lo v)) (lo w) (hi v) h) := by
    obtain ⟨h,p,_,z⟩ := a v
    simp only [record,lo_cp,hi_cp] at z
    obtain ⟨_,l,t,p₁,p₂,p₃,p₄⟩ := z
    have y := writes.unique p₁ q
    exact ⟨⟨_,p₂⟩,⟨_,u.localAt _ _ _ _ (flip (y.mono l)) p₃⟩,
      ⟨_,(smallStep_ext _ _ _ _ _ _ _ _ (y.mono t)).mpr p₄⟩⟩
  have t := (tailSmall_iff e d V B (sample w) (S (rankCost n)) (lo w) b).mpr
    (fun v => (r v).2.2)
  have bi : b ≤ i := ll (hi_bound _) (hi_bound _)
  exact ⟨B,q,⟨g,fun v => (r v).2.1⟩,fun k h => t k (ll bi h),(r 0).1⟩

def challenge (e d : N M) (V : Real M) (P : N M → N M → Real M → Prop)
    (n l : N M) (z : Real M) :=
  ∃ B w, Runs e (join V z) B ∧ picked P n B w ∧
    low e d V B (sample w) l (lo w) ∧ ∃ h, trial d V (sample w) (lo w) h z

theorem pull_complete (u : Stages V P) (a : challenge e d V P n (S (rankCost n)) s) :
    ∃ i, accepted (pull e d V P) n i s := by
  obtain ⟨B,w,q,⟨g,f⟩,⟨b,t⟩,h,z⟩ := a
  refine ⟨cp w (cp g b),?_⟩
  intro r
  obtain ⟨m,v⟩ := f r
  obtain ⟨j,p⟩ := (tailSmall_iff e d V B (sample w) (S (rankCost n)) (lo w) b).mp t r
  let k := plus (S r) (plus m (plus b (lo r)))
  have l : S r ≤ k := leP _ _
  have km : m ≤ k := ll (leP _ _) (leQ _ _)
  have kb : plus b (lo r) ≤ k := ll (leQ _ _) (leQ _ _)
  have y := sample_agrees B k
  obtain ⟨H,hb⟩ := Runs.prefix q k
  let a := cp (Cyl B k) (cp m j)
  refine ⟨plus (S a) (plus h H),a,tll (next _) (leP _ _),?_⟩
  simp only [record,a,lo_cp,hi_cp,show lo (Cyl B k) = k from lo_tab _ _]
  exact ⟨l,km,kb,(hb.change y).grow (ll (leQ _ _) (leQ _ _)),writes.grow z (ll (leP _ _) (leQ _ _)),
    u.localAt _ _ _ _ (y.mono km) v,(smallStep_ext _ _ _ _ _ _ _ _ (y.mono kb)).mp p⟩

theorem challenge_iff (u : Stages V P) (e d n : N M) (s : Real M) :
    challenge e d V P n (S (rankCost n)) s ↔ ∃ i, accepted (pull e d V P) n i s := by
  refine ⟨pull_complete u,?_⟩
  rintro ⟨i,p⟩
  obtain ⟨B,a,b,c,g⟩ := pull_sound u p
  exact ⟨B,lo i,a,b,⟨i,c⟩,g⟩

theorem committed_cover (u : Stages V P) (g : ∀ n, single (picked P n)) (e d : N M) :
    ∃ U, Stages (jump (jump V)) U ∧ (∀ n t, stretch (size (U n t) t) n ≤ pow t) ∧
      ∀ s, MartinLof (jump V) s → ∀ n j,
        challenge e d V P (cp n j) (S (plus n (S j))) s → ∃ t, U n t s := by
  obtain ⟨U,r,a,b⟩ := upper_stages (pull_stages u e d) g (fun _ _ _ p => pull_sound u p)
  refine ⟨U,r,a,?_⟩
  intro s rnd n j p
  have q : challenge e d V P (cp n j) (S (rankCost (cp n j))) s := by
    simpa only [rankCost,lo_cp,hi_cp] using p
  obtain ⟨i,w⟩ := pull_complete u q
  exact b s rnd n j i w

theorem committed_avoid (u : Stages V P) (g : ∀ n, single (picked P n))
    (e d : N M) (rnd : MartinLof (jump (jump V)) s) :
    ∃ m, ∀ n, m ≤ n → ∀ j, ¬ challenge e d V P (cp n j) (S (plus n (S j))) s := by
  obtain ⟨U,r,a,b⟩ := committed_cover u g e d
  obtain ⟨m,h⟩ := summable r a rnd
  refine ⟨m,fun n l j q => ?_⟩
  obtain ⟨t,c⟩ := b s (random_down (le_jump _) rnd) n j q
  exact h n l t c

end CohenInternal
