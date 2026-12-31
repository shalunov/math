import MartinLR.Recovery.NearPrice
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {I J K : Γ → N M} {C : Γ → Real M}

open FirstJump.Coding.Internal (Later finite_later Binary)
variable {o R R' u' r' s' y' : Real M} {e g m : N M} {R₀ T Y : Γ → Real M}

open FirstJump
variable {β C₀ τ μ : Real M → Real M}

def reply (m l : N M) (R : Real M) := look l (Cyl (evenPart R) m)

def Probe (o : Real M) (e g n k m l : N M) (z : Real M) :=
  let v := reply m l (evenPart z)
  lo v = 1 ∧ lo (hi v) = k ∧ Signal o e g n k (evenPart z) (oddPart z) (sample (hi v))

def useBits (k m : N M) := k +ₙ ev m

theorem probeR (o : Real M) (e g n k m l : N M) : Region M (Probe o e g n k m l) := by
  intro Γ A C z
  let v := (Num.const l).look (cylD (evenD (evenD z)) (Num.const m))
  exact (v.lo.eq (Num.const _)).and ((v.hi.lo.eq (Num.const _)).and
    (signalD o e g n (Num.const k) (evenD z) (oddD z) (sampleD v.hi)))

theorem probeL (o : Real M) (e g n k m l : N M) :
    Local (ev (useBits k m)) (Probe o e g n k m l) := by
  intro x y a h
  obtain ⟨p,q⟩ := split_agree a
  have d : reply m l (evenPart x) = reply m l (evenPart y) :=
    congrArg (look l) (cyl_eq (split_agree (p.mono (leQ ..))).1)
  unfold Probe
  rw [←d]
  exact ⟨h.1,h.2.1,signal_extends h.2.2 (refl _) (p.mono (leP ..))
    (q.mono (leP ..)) (fun _ _ => rfl)⟩

theorem accept_iff {v : N M} : accept v = some w ↔ lo v = 1 ∧ hi v = w := by
  unfold accept
  split
  · exact ⟨fun t => ⟨‹_›,Option.some.inj t⟩,fun t => congrArg some t.2⟩
  exact ⟨(fun t => nomatch t),fun t => (‹lo v ≠ 1› t.1).elim⟩

theorem observed_probe (v : Correct z k (table m l)) (h : Observed o e g n w k m l R) :
    NearFull (fun s => Probe o e g n k m l (join R s)) w := by
  obtain ⟨p,b,t⟩ := h
  obtain ⟨x,q⟩ := move_total (evenPart (evenPart R)) (oddPart (evenPart R)) z
  have u := v (evenPart R) x q p b
  have a : lo p = k := by rw [u,Cyl,lo_tab]
  have c : lo (reply m l R) = 1 ∧ hi (reply m l R) = p := accept_iff.mp b
  apply near_mono t
  intro s h
  simp only [Probe,even_join,odd_join,c.2]
  exact ⟨c.1,a,h _ (sample_mem _)⟩

theorem probe_all (v : Probe o e g n k m l (join R s)) :
    ∃ p, table m l (evenPart R) = some p ∧ lo p = k ∧
      ∀ y, InCyl y p → Signal o e g n k R s y := by
  simp only [Probe,even_join,odd_join] at v
  refine ⟨_,accept_iff.mpr ⟨v.1,rfl⟩,v.2.1,fun y q => ?_⟩
  have a : Agree (sample (hi (reply m l R))) y (lo (hi (reply m l R))) := InCyl.same (sample_mem _) q
  rw [v.2.1] at a
  exact signal_extends v.2.2 (refl _) (fun _ _ => rfl) (fun _ _ => rfl) a

end Triangle
end MartinLR.Recovery
