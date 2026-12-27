import IU883Coding
import IU882ConeLaw
open IU16410 IU823FO IU622F IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU883
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

def Close (x y : Real M) (n : N M) := ∀ i, i < n → bit x i = bit y i
def ClosedRange (M : Model.{u}) (R : M.obj) :=
  ∀ x : Real M, (∀ n, ∃ y, M.mem y.v R ∧ Close x y n) → M.mem x.v R

/-- Every internal cover by basic cylinders has an internal finite subcover.
The codes used are a subset of an initial segment of internal omega. -/
def CompactRange (M : Model.{u}) (R : M.obj) :=
  ∀ U : M.obj, (∀ x : Real M, M.mem x.v R → ∃ w : N M, M.mem w.v U ∧ Cylinder w x) →
    ∃ (V : M.obj) (b : N M), M.sub V U ∧ M.sub V b.v ∧
      ∀ x : Real M, M.mem x.v R → ∃ w : N M, M.mem w.v V ∧ Cylinder w x

def Live (R U : M.obj) (w : N M) :=
  ∀ b : N M, ∃ x : Real M, M.mem x.v R ∧ Cylinder w x ∧
    ∀ j : N M, j < b → M.mem j.v U → ¬ Cylinder j x

theorem live_d (R U : M.obj) (h : Num A i) : D A (fun t => Live R U (i t)) := by
  apply D.allN
  apply D.exR
  have x := RV.view (V.last A.up)
  apply D.and (x.v.mem (V.const _))
  apply D.and (dCylinder h.up.up x)
  apply D.allN
  have z := Num.norm (V.last A.up.up)
  exact (z.lt (Num.norm (V.last _)).up.up).imp
    ((z.v.mem (V.const _)).imp (dCylinder z x.up).neg)

def extendLive (R U : M.obj) (_ w : N M) :=
  if Live R U (snoc w 0) then snoc w 0 else snoc w 1

theorem ext_step (R U : M.obj) : Step (extendLive R U) := by
  intro Δ B j k _ b
  exact Num.cond (live_d R U (numSnoc b (Num.const _))) (numSnoc b (Num.const _))
    (numSnoc b (Num.const _))

theorem cylinder_next {w : N M} {x : Real M} (c : Cylinder w x) :
    Cylinder (snoc w (bit x (lo w))) x := by
  intro i l
  have r := snoc_spec w (bit x (lo w))
  rw [r.2.1] at l
  rcases ltS.mp l with e|e
  · rw [e,r.2.2,bit_bool]
  · rw [← r.1.2 i e]; exact c i e

theorem live_next {R U : M.obj} {w : N M} (h : Live R U w) (n : N M) :
    Live R U (extendLive R U n w) := by
  unfold extendLive
  split
  · assumption
  rename_i dead
  obtain ⟨b,f⟩ := Classical.not_forall.mp dead
  intro k
  obtain ⟨x,r,c,t⟩ := h (plus b k)
  have u := cylinder_next c
  have ne : bit x (lo w) ≠ 0 := by
    intro q
    rw [q] at u
    exact f ⟨x,r,u,fun j l => t _ (tll l (leP b k))⟩
  have eq : bit x (lo w) = 1 := (bit_bool x _).symm.trans (ite_eq_right ne)
  rw [eq] at u
  exact ⟨x,r,u,fun j l => t _ (tll l (leQ b k))⟩

theorem live_path_exists {R U : M.obj} (h : Live R U 0) :
    ∃ x : Real M, ∀ n : N M, ∃ y : Real M, M.mem y.v R ∧ Close x y n ∧
      ∀ j : N M, j < n → M.mem j.v U → ¬ Cylinder j y := by
  let f := iter 0 (extendLive R U)
  have inside : Inside f := graph_exists (by
    apply Num.iter (Num.const _) (Num.norm (V.root M))
    apply ext_step <;> fo)
  have ch : Chain f := by
    refine ⟨inside,fun n => ?_,fun n => ?_⟩
    · change lo (f n) < lo (iter 0 (extendLive R U) (S n))
      rw [iter_succ _ (ext_step R U),extendLive]
      change lo (f n) < lo (if Live R U (snoc (f n) 0) then snoc (f n) 0 else snoc (f n) 1)
      split <;> rw [(snoc_spec _ _).2.1] <;> exact next _
    · change Pre (f n) (iter 0 (extendLive R U) (S n))
      rw [iter_succ _ (ext_step R U),extendLive]
      split <;> exact (snoc_spec _ _).1
  have g : ∀ n, Live R U (f n) := by
    apply D.ind (r:=fun n => Live R U (f n))
    · exact live_d _ _ ((FnV.fixed inside).call (Num.norm (V.root _)))
    · unfold f; rwa [iter_zero _ (ext_step R U)]
    · intro n ih; unfold f; rw [iter_succ _ (ext_step R U)]; exact live_next ih _
  have hlim : Inside (lim f) := graph_exists (by
    have j := Num.norm (V.root M)
    exact ((FnV.fixed inside).call j.s).look j)
  refine ⟨tape (lim f),fun n => ?_⟩
  obtain ⟨y,r,c,t⟩ := g n n
  refine ⟨y,r,fun i l => ?_,t⟩
  have e := tll l (ch.size n)
  rw [hlim.bit_tape,ch.readout e,c _ e]

theorem closed_compact {R : M.obj} (h : ClosedRange M R) : CompactRange M R := by
  intro U cover
  have s : ¬ Live R U 0 := by
    intro alive
    obtain ⟨x,a⟩ := live_path_exists alive
    have r := h x fun n => let ⟨y,k,c,_⟩ := a n; ⟨y,k,c⟩
    obtain ⟨w,j,p⟩ := cover x r
    obtain ⟨y,_,q,t⟩ := a (S (plus w (lo w)))
    apply t w (ltS.mpr (leP _ _)) j
    intro i l
    rw [← q i (tll l (ll (leQ _ _) (.inr (next _))))]
    exact p _ l
  obtain ⟨b,f⟩ := Classical.not_forall.mp s
  obtain ⟨V,e⟩ := sep U ((V.root M).mem (V.const b.v))
  refine ⟨V,b,fun _ u => ((e _).mp u).1,fun _ u => ((e _).mp u).2,fun x r => ?_⟩
  apply byContradiction
  intro bad
  refine f ⟨x,r,?_,fun j t m c => bad ⟨j,(e _).mpr ⟨m,t⟩,c⟩⟩
  intro i l
  rw [lo_zero] at l
  exact (lt0 _ l).elim

end IU883
