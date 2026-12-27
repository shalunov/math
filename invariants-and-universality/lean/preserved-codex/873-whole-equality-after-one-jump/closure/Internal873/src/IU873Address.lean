import IU873Maximal
/-! A closed chart locks the input prefix at a fixed internal depth.
The chosen word is used only in mass estimates; the actual voting
program hardwires the word and does not query the closed set. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4400000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

variable {j k : Γ → N M} {y : Γ → Real M}
open IU873.Machine (matchesAt matchesD matchesL matches_mono matches_union preimage Found foundD padded paddedD totalCount spillCount Spill spillR Passed Leak Crosses)

open IU873.Machine (Recovers PieceDomain inverse_window)
variable {B W s r C : Real M} {G : M.obj} {p q J w n m : N M}

def Traces (B : Real M) (p : N M) (a y : Real M) (n : N M) :=
  ∀ j, j < n → padded (join B a) p j = bit y j

theorem tracesD (B : Real M) (p : N M) (a : RV A x) (r : RV A y) (n : Num A i) :
    D A fun z => Traces B p (x z) (y z) (i z) := by
  apply D.allN
  let t := Num.norm (V.last A)
  exact (t.lt n.up).imp
    ((paddedD (joinV (RV.const _) a.up) (Num.const _) t).eq (bitD r.up t))

def Names (B W : Real M) (p J w t : N M) :=
  ∀ a, ¬ OpenAt W 0 a → Traces B p a (unword w) (lo w) → t = Cyl a J
def addr (B W : Real M) (p J w : N M) := pick 0 (Names B W p J w)
def Locked (B W : Real M) (p J w : N M) := Names B W p J w (addr B W p J w)

theorem namesD (B W : Real M) (p J : N M) (w : Num A i) (t : Num A j) :
    D A fun z => Names B W p J (i z) (j z) := by
  apply IU881.allR
  let a := RV.view (V.last A)
  exact (openD (RV.const W) (Num.const _) a).neg.imp
    ((tracesD B p a (unwordD w.up) w.up.lo).imp (t.up.eq (cylD a (Num.const _))))

theorem addrD (B W : Real M) (p J : N M) (w : Num A i) :
    Num A fun z => addr B W p J (i z) :=
  Num.pick (r:=fun z => Names B W p J (i z)) (namesD _ _ _ _ w.up (Num.norm (V.last _)))

theorem addrIn (B W : Real M) (p J : N M) : Inside (addr B W p J) :=
  graph_exists (addrD B W p J (Num.norm (V.root _)))

theorem lockedD (B W : Real M) (p J : N M) : LocalPred M (Locked B W p J) :=
  fun w => namesD B W p J w (addrD B W p J w)

theorem unword_agree (r : Real M) (n : N M) : Agree r (unword (Cyl r n)) n :=
  agreeCyl (unword_cyl _)

theorem traces_own (c : Recovers B G p q s r) (n : N M) :
    Traces B p s (unword (Cyl r n)) (lo (Cyl r n)) := by
  rw [show lo (Cyl r n) = n from lo_tab _ _]
  exact fun j l => (c.1 j).trans (unword_agree r n j l)

def Knows (B W s r : Real M) (p J : N M) :=
  ∃ k, ∀ n, k ≤ n → ∀ a, ¬ OpenAt W 0 a → Traces B p a r n → Agree s a J

theorem knowsD (B W s r : Real M) (p : N M) : LocalPred M (Knows B W s r p) := by
  intro Δ A i t
  apply D.exN; apply D.allN
  let n := Num.norm (V.last A.up)
  apply D.imp ((Num.norm (V.last A)).up.le n)
  apply IU881.allR
  let a := RV.view (V.last A.up.up)
  exact (openD (RV.const _) (Num.const _) a).neg.imp
    ((tracesD B p a (RV.const _) n.up).imp (agreeD (RV.const _) a t.up.up.up))

theorem knows (g : Borel G C) (d : PieceDomain B G p q W)
    (c : Recovers B G p q s r) (J : N M) : Knows B W s r p J := by
  apply D.ind (r:=Knows B W s r p) (knowsD _ _ _ _ _ (Num.norm (V.root _))) _ _ J
  · exact ⟨0,fun _ _ _ _ _ i l => (lt0 i l).elim⟩
  rintro i ⟨k,t⟩
  obtain ⟨j,u⟩ := inverse_window g c d i
  refine ⟨plus k j,fun n l a v r b m => ?_⟩
  rcases ltS.mp m with rfl|e
  · exact ((u n (ll (leQ _ _) l) a r).resolve_left (fun h => v (stage_open _ h))).symm
  exact t n (ll (leP _ _) l) a v r _ e

theorem locked_eventually (g : Borel G C) (d : PieceDomain B G p q W)
    (c : Recovers B G p q s r) (x : ¬ OpenAt W 0 s) (J : N M) :
    ∃ k, ∀ n, k ≤ n → Locked B W p J (Cyl r n) := by
  obtain ⟨k,t⟩ := knows g d c J
  refine ⟨k,fun n l => ?_⟩
  have z : Names B W p J (Cyl r n) (Cyl s J) := by
    intro a v u
    rw [show lo (Cyl r n) = n from lo_tab _ _] at u
    exact cyl_eq (t n l a v fun i e => (u i e).trans (unword_agree r n i e).symm)
  rw [Locked,addr,pick_spec z (fun _ h => h s x (traces_own c n))]
  exact z

theorem match_word (B r : Real M) (p τ n m : N M) :
    matchesAt B (unword (Cyl r n)) p τ (lo (Cyl r n)) m = matchesAt B r p τ n m := by
  rw [show lo (Cyl r n) = n from lo_tab _ _]
  funext a
  apply propext
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro l
  rw [unword_agree r n j l]

end IU873
