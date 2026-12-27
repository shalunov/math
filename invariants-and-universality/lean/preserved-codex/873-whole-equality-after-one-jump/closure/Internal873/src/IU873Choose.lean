import IU873Count
import IU873Fair
/-! At precision e+1 find a dyadic threshold that is reached and whose
successor is never reached. A single existential jump query tests the latter. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


def meets (z : Real M) (e v n : N M) :=
  stretch v n ≤ stretch (mass z e n) (S e)
def good (z : Real M) (e t : N M) :=
  meets z e (lo t) (hi t) ∧ ¬ ∃ i, meets z e (S (lo t)) i

theorem comp_scale (h : Computes o a) (v : Computes o b) :
    Computes o (fun i => stretch (a i) (b i)) := by
  open Computes in
    exact loop (s:=fun _ _ k => plus k k) v h (ident.right.right.add ident.right.right)

theorem check_meets (z : Real M) (u : Computes (bit z) a) (v : Computes (bit z) b)
    (t : Computes (bit z) c) : Check (bit z) (fun i => meets z (a i) (b i) (c i)) :=
  Check.le (comp_scale v t) (comp_scale (mass_computable z u t) u.succ)

theorem check_good (z : Real M) : Check (bit (jump z)) (fun i => good z (lo i) (hi i)) := by
  obtain ⟨f,h,r⟩ := check_meets z Computes.ident.left Computes.ident.right.left
    Computes.ident.right.right
  have a : Check (bit (jump z)) (fun i => meets z (lo i) (lo (hi i)) (hi (hi i))) :=
    ⟨f,Computes.trans (le_jump z) h,r⟩
  obtain ⟨code,e⟩ := jump_test (z:=z)
    (R:=fun i j => meets z (lo i) (S (lo (hi i))) j)
    (check_meets z Computes.ident.left.left Computes.ident.left.right.left.succ
      Computes.ident.right)
  exact a.and (((Check.eq ((Computes.self (bitIn (jump z))).ap
    ((Computes.kon code).pair Computes.ident)) (Computes.kon 1)).congr e).neg)

theorem open_approx (z : Real M) (e : N M) :
    ∃ E, ∀ n, stage E 0 n = approx z e n := by
  obtain ⟨E,t⟩ := pack_stages (approxD z e) (approxL z e) (fun l => approx_mono z e l)
  exact ⟨E,fun n => funext fun a => propext (t _ n a)⟩

theorem meets_reaches {E z : Real M} {e : N M} (d : ∀ n, stage E 0 n = approx z e n)
    (v n : N M) : meets z e v n ↔ Reaches E 0 (S e) v n := by
  change _ ↔ stretch v n ≤ stretch (size (stage E 0 n) n) (S e)
  rw [d];exact Iff.rfl

theorem good_exists (z : Real M) (e : N M) : ∃ t, good z e t := by
  obtain ⟨E,r⟩ := open_approx z e
  obtain ⟨n,v,h,p⟩ := near_stage E 0 (S e)
  refine ⟨cp v n,?_⟩
  rw [good,lo_cp,hi_cp]
  exact ⟨(meets_reaches r _ _).mpr h,fun ⟨j,u⟩ => p ⟨j,(meets_reaches r _ _).mp u⟩⟩

theorem select_stage (z : Real M) :
    ∃ t, Computes (bit (jump z)) t ∧ ∀ e, good z e (t e) := by
  obtain ⟨f,h,q⟩ := check_good z
  have u (e j) : f (cp e j) = 0 ↔ good z e j := by simpa only [lo_cp,hi_cp] using q (cp e j)
  let t := fun e => minim (fun j => f (cp e j) = 0)
  have p (e) : IU823FO.Machine.Smallest (fun j => f (cp e j) = 0) (t e) := by
    obtain ⟨j,d⟩ := good_exists z e
    exact min_spec (fun v => (((FnV.fixed h.1).call ((Num.const e).cp v))).eq (Num.const 0))
      ⟨j,(u e _).mpr d⟩
  exact ⟨t,h.search (fun e => p e),fun e => (u e _).mp (p e).1⟩

def miss (z : Real M) (e t : N M) (a : Real M) :=
  Halts (join z a) e ∧ ¬approx z e (hi t) a

theorem thin_miss {z : Real M} {e t : N M} (g : good z e t) :
    Thin (miss z e t) (S e) := by
  obtain ⟨E,r⟩ := open_approx z e
  have near : NearStage E 0 (S e) (hi t) :=
    ⟨lo t,(meets_reaches r _ _).mp g.1,fun ⟨j,u⟩ => g.2 ⟨j,(meets_reaches r _ _).mpr u⟩⟩
  let F := Tail E 0 (hi t)
  have d : ChoiceDef M F := fun i v =>
    (stageD (RV.const E) (Num.const 0) i v).and ((stageR E 0 (hi t)) v).neg
  have empty (n) (h : n < hi t) (a) (p : F n a) : False :=
    p.2 (stage_mono (.inr h) _ p.1)
  have l (n) : Local n (F n) :=
    (total (hi t) n).elim (tailL E 0) (fun u a _ _ p => (empty n u a p).elim)
  apply pack_thin d l (fun u _ v => ⟨stage_mono u _ v.1,v.2⟩)
  · intro n
    rcases total (hi t) n with v|v
    · exact near_tail near v
    have zero : size (F n) n = 0 := Card.value (Card.zero
      (P:=slice (F n) n) (fun _ ⟨a,_,p⟩ => empty n v a p))
    rw [zero,zero_stretch];exact zle _
  rintro a ⟨h,u⟩
  obtain ⟨n,w⟩ := (approx_union z a e).mp ((jump_bit _ _).mpr h)
  refine ⟨n,?_⟩
  unfold F Tail
  rw [r,r]
  exact ⟨w,u⟩

end IU873.Machine
