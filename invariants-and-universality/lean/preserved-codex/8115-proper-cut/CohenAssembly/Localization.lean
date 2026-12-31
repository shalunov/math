import CohenInternal.Selection
import RR.ModelOvertCut
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenAssembly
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
open CohenInternal
open RR.Internal.Listing.Lottery.Shift

open Reading
variable {T Q : Real M → Prop} {F : N M → Real M → Prop}

def one (x : N M) := S (lo x)
def quarter (x : N M) := S (one x)
def eighth (x : N M) := S (quarter x)
def margin (x : N M) := S (eighth x)

theorem windowR (w : N M) : Region M (fun x => InCyl x w) := fun a => inCylD a (Num.const _)
theorem windowL (w : N M) : Local (lo w) (fun x => InCyl x w) := fun _ _ a p => p.transfer a

theorem window_large (w : N M) : ¬ Thin (fun x => InCyl x w) (one w) := by
  intro h
  have g := clopen_price (windowR _) (windowL _) h
  have e := sample_count w 0
  rw [comm,p0,pow,stretch_zero] at e
  rw [e,one,stretch_s] at g
  have r := strictR (pow (lo w)) (pow_pos (lo w))
  rw [p0] at r
  exact nlt g r

theorem window_eq (x : Real M) (m : N M) :
    (fun z => InCyl z (Cyl x m)) = onBlock universeSet x m := by
  funext z
  exact propext ⟨fun t => ⟨agreeCyl t,trivial⟩,fun p => (own _ _).transfer
    (by rw [Cyl,lo_tab];exact p.1)⟩

theorem full_price (x : Real M) (a : m ≤ t) :
    stretch (amt universeSet x m t) m = pow t := by
  obtain ⟨r,rfl⟩ := apart a
  have e := sample_count (Cyl x m) r
  rw [window_eq,show lo (Cyl x m) = m from lo_tab _ _] at e
  rw [comm m r,amt,e,pow,← stretch_assoc]
  rfl

theorem window_debit (U : Real M) (x : Real M) (m b : N M)
    (h : ¬Cut true U b x m) :
    Thin (fun z => InCyl z (Cyl x m) ∧ OpenAt U 0 z) (plus b m) := by
  let F (n : N M) := onBlock (stage U 0 (plus m n)) x m
  have a : ChoiceDef M F := fun i z => (agreeD (RV.const _) z (Num.const _)).and
    (stageD (RV.const _) (Num.const _) ((Num.const _).add i) z)
  have d : nested F := fun l _ p => ⟨p.1,stage_mono (monoR m l) _ p.2⟩
  have w (n) : Local (plus m n) (F n) := blockL (stageL _ _ _) _ (leP _ _)
  have q (n) : Thin (F n) (plus b m) := by
    let t := plus m n
    have l : m ≤ t := leP _ _
    have z : ¬Exit.Gain b (amt universeSet x m t) (amt (leftIn U t) x m t) :=
      fun g => h ⟨t,zle _,l,g⟩
    have r := partition l (leftR U t) (leftL U t) x
    have s := arithmetic r z
    have v : (fun y => ¬leftIn U t y) = stage U 0 t := by funext y;simp [leftIn]
    rw [v] at s
    apply clopen_thin (P:=F n) (fun y => a (Num.const n) y) (w n)
    rw [stretch_assoc,← full_price x l]
    exact stretch_mono _ s
  apply (union_price a d (fun n => (w n).overt) q).sub
  rintro z ⟨p,v⟩
  obtain ⟨n,r⟩ := (covered _ _ _).mp v
  exact ⟨n,agreeCyl p,stage_mono (leQ _ _) _ r⟩

/-- A large definable section has a cylinder where its complement costs
at most one sixteenth of the cylinder. -/
theorem localize (ad : AD M) (t : Region M T) (v : ¬Thin T k) :
    ∃ w, Thin (fun x => InCyl x w ∧ ¬T x) (margin w) := by
  apply Classical.byContradiction
  intro bad
  apply v
  apply from_closed ad t
  intro U r
  apply closed_gap (b:=S (S (S (S 0))))
  intro x m
  apply Classical.byContradiction
  intro g
  apply bad
  have h := window_debit U x m _ g
  rw [comm,ps,ps,ps,ps,p0] at h
  refine ⟨Cyl x m,?_⟩
  unfold margin eighth quarter one
  rw [Cyl,lo_tab]
  exact h.sub fun z p => ⟨p.1,not_not.mp (fun b => p.2 (r z b))⟩

theorem eventually_on (ad : AD M) (d : ChoiceDef M F) (u : nested F)
    (r : Region M T) (h : ∀ x, T x → ∃ i, F i x) (k : N M) :
    ∃ n, Thin (fun x => T x ∧ ¬F n x) k := by
  let U i x := T x → F i x
  have p : ChoiceDef M U := fun i x => (r x).imp (d i x)
  have q : nested U := fun l x v g => u l x (v g)
  obtain ⟨n,g⟩ := eventual_all ad p q (by
    intro x
    by_cases t : T x
    · obtain ⟨i,b⟩ := h x t
      exact ⟨i,fun _ => b⟩
    exact ⟨0,fun v => (t v).elim⟩) k
  exact ⟨n,g.sub fun _ a b => a.2 (b a.1)⟩

end CohenAssembly
