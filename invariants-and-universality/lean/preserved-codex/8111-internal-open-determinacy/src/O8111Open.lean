import K8111Boards

/-! Internal cylinder codes for the original open payoff on pairs of plays. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b c : Γ → M.obj}
variable {O U G X α β : M.obj} {x y n d : N M} {p q : Plays M}

/-- Cylinder addresses retain their length in each of the paired tables. -/
def OpenHit (M : Model.{u}) (U O : M.obj) : Prop :=
  M.sub O M.omega ∧ ∀ p : Plays M, WinSet M U p ↔
    ∃ n : N M, M.mem ((playBasis M).front ((plays M).addr p) n).v O

namespace Reach

def front (p : Plays M) (n : N M) := (playBasis M).front (addr p) n

theorem length_front (p : Plays M) (n : N M) : lo (lo (front p n)) = n := by
  rw [front,play_front,lo_cp,lo_tab]

theorem addr_wins (U : M.obj) (p : Plays M) : WinSet M U p ↔ M.mem (addr p) U := by
  constructor
  · rintro ⟨z,⟨f,g,h,k,rfl⟩,v⟩
    rw [h.eq p.1.2.graph,k.eq p.2.2.graph] at v
    exact v
  exact fun v => ⟨addr p,⟨_,_,p.1.2.graph,p.2.2.graph,rfl⟩,v⟩

def cellFront (M : Model.{u}) (z : M.obj) (n : N M) :=
  (playBasis M).front ((playBasis M).norm z) n

def goodWord (U : M.obj) (w : N M) :=
  (∃ z n, cellFront M z n = w) ∧
  ∀ z n, cellFront M z n = w → M.mem ((playBasis M).norm z) U

theorem goodWordD (U : M.obj) (m : Num A i) : D A (fun t => goodWord U (i t)) := by
  let z := (playBasis M).normD (V.last A).up
  let g := ((playBasis M).frontD z (Num.norm (V.last A.up))).eq m.up.up
  apply D.and
  · apply D.ex; apply D.exN; exact g
  apply D.all; apply D.allN
  exact g.imp (z.mem (V.const U))

theorem good_iff (U : M.obj) (p : Plays M) (n : N M) :
    goodWord U (front p n) ↔
      ∀ q, (plays M).near p q n → WinSet M U q := by
  have e (q : Plays M) (j) : cellFront M (addr q) j = front q j := by
    unfold cellFront front addr
    rw [(playBasis M).fix q]
  constructor
  · intro v q a
    exact (addr_wins U q).mpr (by
      have d := v.2 (addr q) n ((e q n).trans (((playBasis M).near p q n).mp a).symm)
      unfold addr at d
      rwa [(playBasis M).fix q] at d)
  intro h
  refine ⟨⟨addr p,n,e p n⟩,?_⟩
  intro z j t
  obtain ⟨q,r⟩ := (playBasis M).range z
  unfold cellFront at t
  rw [r] at t ⊢
  change front q j = front p n at t
  have l : j = n := by rw [← length_front q j,t,length_front]
  subst j
  exact (addr_wins U q).mp (h q (((playBasis M).near p q n).mpr t.symm))

end Reach

theorem open_hit_iff (M : Model.{u}) (U : M.obj) :
    (plays M).IsOpen (WinSet M U) ↔ ∃ O, OpenHit M U O := by
  constructor
  · intro op
    obtain ⟨O,h⟩ := sep M.omega (Reach.goodWordD U (Num.norm (V.root M)))
    refine ⟨O,fun _ a => ((h _).mp a).1,fun p => ?_⟩
    have e (n : N M) : M.mem (Reach.front p n).v O ↔
        ∀ q, (plays M).near p q n → WinSet M U q := by
      rw [h,asN_v,and_iff_right (Reach.front p n).ok,Reach.good_iff]
    constructor
    · intro v
      obtain ⟨n,d⟩ := op p v
      exact ⟨n,(e n).mpr d⟩
    rintro ⟨n,g⟩
    exact (e n).mp g p (((playBasis M).near _ _ _).mpr rfl)
  rintro ⟨O,_,h⟩ p t
  obtain ⟨n,v⟩ := (h p).mp t
  refine ⟨n,fun q l => (h q).mpr ⟨n,?_⟩⟩
  rw [← ((playBasis M).near p q n).mp l]
  exact v

end IU8111DC
