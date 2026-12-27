import IU8101Plan

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

namespace Plan
variable {D : Plan M} {i j b : N M} {ad : AD M}
namespace Ready
variable (p : D.Ready ad R O) (u : D.Sound b)
include p u

theorem growing (i : N M) : D.Sound (D.route b i) ∧ i ≤ lo (D.route b i) := by
  apply IU823FO.D.ind (r:=fun j => D.Sound (D.route b j) ∧ j ≤ lo (D.route b j)) _ _ _ i
  · let n := Num.norm (V.root M)
    exact (D.soundD (D.routeN b n)).and (n.le (D.routeN b n).lo)
  · rw [route,iter_zero _ D.step]
    exact ⟨u,zle _⟩
  intro j h
  have v := p.progress h.1
  rw [route,iter_succ _ D.step]
  exact ⟨v.1,Sle.mpr (llt h.2 v.2.1)⟩

theorem extending (k : i ≤ j) :
    lo (D.route b i) ≤ lo (D.route b j) ∧
    rest M (initial M (lo (D.route b i)).v) (D.atState (D.route b j)) = D.atState (D.route b i) := by
  let a := D.route b i
  let e := fun r => lo a ≤ lo (D.route b r) ∧
    rest M (initial M (lo a).v) (D.atState (D.route b r)) = D.atState a
  have t : e i := by
    refine ⟨refl _,?_⟩
    apply On.ext (rest_spec _ _ _).1 ((mem_part _ _ _ _).mp (p.growing u i).1.2.1).1
    exact (rest_spec _ _ _).2
  apply IU823FO.D.ind (r:=fun r => i ≤ r → e r) _ _ _ j k
  · let n := Num.norm (V.root M)
    let w := D.routeN b n
    exact ((Num.const i).le n).imp (((Num.const (lo a)).le w.lo).and
      ((restV (V.const _) (D.stateV w)).eq (V.const _)))
  · intro v
    rwa [← anti v (zle _)]
  intro r ih v
  rcases v with f|f
  · rwa [← f]
  obtain ⟨l,g⟩ := ih (ltS.mp f)
  have w := p.progress (p.growing u r).1
  unfold e
  rw [route,iter_succ _ D.step]
  exact ⟨ll l (.inr w.2.1),(rest_rest (prefix_mono l) _).symm.trans
    ((congrArg (rest M (initial M (lo a).v)) w.2.2.1).trans g)⟩

theorem limit :
    ∃ z, M.mem z (Part M D.X M.omega) ∧ q M D.X D.E M.omega z = D.t ∧
      M.mem z D.W ∧ rest M (initial M (lo b).v) z = D.atState b := by
  let f := fun k => read M (D.atState (D.route b (S (asN M k)))) k
  have v : V (base M) f :=
    (D.stateV (D.routeN b (Num.norm (V.root M)).s)).rd (V.root M)
  let z := tab M M.omega f
  obtain ⟨k,w⟩ := tab_spec M.omega v
  have r (i : N M) : read M z i.v = read M (D.atState (D.route b (S i))) i.v := by
    rw [show read M z i.v = f i.v from w i.v i.ok]
    unfold f
    rw [asN_v]
  have mem (i : N M) : M.mem i.v (initial M (lo (D.route b (S i))).v) :=
    (lt_prefix _ i).mpr (Sle.mp (p.growing u (S i)).2)
  have hz : M.mem z (Part M D.X M.omega) := by
    refine (mem_part _ _ _ _).mpr ⟨k,fun j hj => ?_⟩
    let i : N M := ⟨j,hj⟩
    change M.mem (read M z i.v) (read M D.X i.v)
    rw [r]
    exact ((mem_part _ _ _ _).mp (p.growing u (S i)).1.2.1).2 _ (mem i)
  have proj (j : N M) : rest M (initial M (lo (D.route b j)).v) z = D.atState (D.route b j) := by
    apply On.ext (rest_spec _ _ _).1 ((mem_part _ _ _ _).mp (p.growing u j).1.2.1).1
    intro a ha
    let i : N M := ⟨a,prefix_sub _ _ ha⟩
    have e := (p.extending u (leP j (S i))).2
    have g := (p.extending u (leQ j (S i))).2
    rw [(rest_spec _ _ _).2 a ha]
    change read M z i.v = read M (D.atState (D.route b j)) i.v
    rw [r,← e,← g,(rest_spec _ _ _).2 i.v (mem i),(rest_spec _ _ _).2 i.v ha]
  refine ⟨z,hz,?_,?_,?_⟩
  · have onT : On M M.omega D.t := p.quotient ▸ (q_spec M D.X D.E M.omega D.x).1
    apply On.ext (q_spec _ _ _ _ _).1 onT
    intro a ha
    let i : N M := ⟨a,ha⟩
    have e := (p.growing u (S i)).1.2.2.1
    rw [← proj (S i),q_rest (prefix_sub _)] at e
    rw [← (rest_spec _ _ _).2 _ (mem i),e,(rest_spec _ _ _).2 _ (mem i)]
  · apply (p.witness.2.2.2 z hz).mpr
    intro i
    have g := p.growing u i
    apply p.witness.2.2.1 i _ g.2 z hz
    let j := D.route b i
    have t := (p.progress g.1).2.2.2
    rw [p.boxes.2] at t
    have e : D.route b (S i) = D.advance j := iter_succ b D.step i
    have l := proj (S i)
    rw [e] at l
    apply boxes_inside p.family.codes (prefix_sub (lo (D.advance j))) hz
    rwa [l]
  have g := proj 0
  rwa [route,iter_zero _ D.step] at g
end Ready
end Plan
end Category
end IU8101.FO
