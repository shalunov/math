import IU873Address
/-! A branch on which the relative image never crosses the threshold
at even one locked prefix is charged to its first such output cylinder. -/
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

def narrow (B W : Real M) (p J : N M) := readers B p (addr B W p J)
def Light (B W : Real M) (p J j w : N M) :=
  Locked B W p J w ∧ ¬ ∃ m, lo w ≤ m ∧ Excess (narrow B W p J) 0 j w m

theorem narrowD (B W : Real M) (p J : N M) : CellsD (narrow B W p J) :=
  readersD B p (addrIn B W p J)

theorem lightD (B W : Real M) (p J j : N M) : LocalPred M (Light B W p J j) := by
  intro Δ A i t
  apply D.and (lockedD _ _ _ _ t)
  apply D.neg; apply D.exN
  let m := Num.norm (V.last A)
  exact (t.up.lo.le m).and
    (excessD (narrowD B W p J) (Num.const _) (Num.const _) t.up m)

def always (w _m : N M) := w = w
def faint (B W : Real M) (p J j : N M) :=
  Swept (selectCells (Light B W p J j) always (narrow B W p J))

theorem faint_thin (B W : Real M) (p J j : N M) : Thin (faint B W p J j) j := by
  have t : GateD (M:=M) always := fun w _ => w.eq w
  have d : LocalPred M (Light B W p J j) := lightD B W p J j
  apply selected_budget d t (narrowD B W p J) (fun _ _ _ => readersL _ _ _ _ _)
    (readersS _ _ _) (windowsD M) windowsL (windowsS M) j 0
    (fun _ {_ _} _ => id) (fun w {_ _} l => readers_mono _ _ _ w l)
    _ (trivial_budget (select_coherent d t (windowsD M) windowsL (windowsS M)))
  rintro w m ⟨v,l,_⟩
  apply cancel_stretch (n:=lo w)
  rw [stretch_zero,window_size l,stretch_swap,← stretch_assoc]
  apply (total _ _).resolve_right
  intro h
  apply v.2.1.2
  refine ⟨m,l,?_⟩
  unfold Excess
  rw [stretch_zero]
  exact h

theorem faint_stop {j : N M} (c : Recovers B G p q s r) (a : ¬OpenAt W 0 s)
    (h : ∃ n, Light B W p J j (Cyl r n)) : faint B W p J j s := by
  obtain ⟨i,t⟩ := stop_exists (lightD _ _ _ _ _) r h
  have e := t.2.1.1 s a (traces_own c i)
  have b : preimage B (unword (Cyl r i)) p (addr B W p J (Cyl r i)) (lo (Cyl r i)) s :=
    ⟨by rw [e];exact own _ _,traces_own c i⟩
  obtain ⟨m,u⟩ := (matches_union _ _ _ _ _ _).mp b
  exact ⟨_,plus (lo (Cyl r i)) m,⟨t,leP _ _,rfl⟩,matches_mono _ _ _ _ _ (leQ _ _) _ u⟩

theorem crosses_of_not_faint {j k : N M} (c : Recovers B G p q s r)
    (a : ¬OpenAt W 0 s) (h : ¬ faint B W p J j s)
    (l : ∀ n, k ≤ n → Locked B W p J (Cyl r n)) :
    Crosses B r p (Cyl s J) 1 j k := by
  intro i
  let n := plus k i
  have u := l n (leP _ _)
  have t := not_not.mp fun v => h (faint_stop c a ⟨n,u,v⟩)
  obtain ⟨m,e,b⟩ := t
  have x := u s a (traces_own c n)
  have z : lo (Cyl r n) = n := lo_tab _ _
  rw [z] at e
  unfold Excess narrow readers at b
  rw [x,match_word,z,stretch_zero] at b
  exact ⟨m,e,b⟩

end IU873
