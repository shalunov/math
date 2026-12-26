import IU841JointLaw
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}

open IU842 (mass)
variable {T A B : M}
variable {P p t U V W J R : M}
variable {F : M}


def Pulse (d : Data M) (f A x : M) :=
  (∀ i, E i A → ap f i x) ∧ (∀ i, E i d.C → ¬ E i A → ap f i d.O)

theorem pulseSum {w : NatI h.zf → Money h.zf} {b : Money h.zf}
    (q : Sums h.zf u v) (s : Sums h.zf (fun _ => b) w) (j k : NatI h.zf)
    (before : ∀ i, i < j → u i = b) (after : ∀ i, j ≤ i → u i = 0)
    (jk : j ≤ k) : v k = w j := by
  have start : v j = w j := trackEq h.zf q.tr s.tr j (by rw [q.zero,s.zero]) (by
    intro i ij e
    rw [q.next,s.next,before _ ij,e])
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨a,fa,ea⟩ := q.tr
  refine internalTail h.zf (fun i => v i = w j)
    (fun i => IU842.G a i (w j).val) (by fm) ?_ j start ?_ k jk
  · intro i
    exact ⟨fun e => e ▸ ea i,fun p => Mass.ext (fa.unique (ea i) p i.nat)⟩
  · intro i ji e
    rw [q.next,e,after i ji,add_zero]

theorem pulseApprox {w : NatI h.zf → Money h.zf} {b : Money h.zf}
    (ll : d.raw L) (ff : fn (el d.C) d.num f) (nx : d.num x) (xi : le x d.I)
    (ps : Pulse d f A x) (ay : ap L A y) (yb : matchCut d y b.val)
    (p : Layers h d.C L f n u) (q : Sums h.zf u v) (s : Sums h.zf (fun _ => b) w) :
    approx h n v = (w (dig h.zf nx.1 n)).divN (denomPos h n) := by
  let j := dig h.zf nx.1 n
  have inside : sub A d.C := (apTyped ll.1.1 ay).1
  have atLayer (i : NatI h.zf) (a : M) (ea : spec a (layer d.C f n.val i.val)) (t : M) :
      E t a ↔ E t A ∧ i < j := by
    constructor
    · intro ta
      have e := (ea _).mp ta
      by_cases tA : E t A
      · exact ⟨tA,(layerIff h ff _ _ (ps.1 _ tA)).mp e⟩
      · obtain ⟨tc,r,k,tr,rk,ik⟩ := e
        rw [apUnique ff tr (ps.2 _ tc tA)] at rk
        rw [apUnique h.zero.1 rk (h.zeroDigits _ n.nat)] at ik
        exact ((zf842 h.zf).empty _ ik).elim
    · rintro ⟨tA,ij⟩
      exact (ea _).mpr ⟨inside _ tA,x,j.val,ps.1 _ tA,digitAt h.zf nx.1 n,ij⟩
  unfold approx
  refine congrArg (fun a : Money h.zf => a.divN (denomPos h n))
    (pulseSum (h := h) q s j _ ?_ ?_ (xi _ _ _ (digitAt h.zf nx.1 n)
      (digitAt h.zf h.unitCode.1.1 n)))
  · intro i ij
    obtain ⟨a,ea⟩ := h.layerSet d.C f n.val i.val
    obtain rfl := h.zf.ext a A fun t => (atLayer i _ ea t).trans (and_iff_left ij)
    exact Mass.ext ((matchExists h (apTyped ll.1.1 ay).2).unique (p.eval ll i ⟨_,ea,ay⟩) yb)
  · intro i ji
    have ez : spec d.z (layer d.C f n.val i.val) := by
      obtain ⟨a,ea⟩ := h.layerSet d.C f n.val i.val
      intro t
      exact (h.zf.empty t).trans (Iff.trans
        (iff_of_false (id : ¬False) (fun s => ji.not_gt s.2))
        ((atLayer i a ea t).symm.trans (ea _)))
    exact Mass.ext ((matchExists h h.zero).unique (p.eval ll i ⟨_,ez,ll.2.1⟩) (matchZero h))
end
end IU841.Link
