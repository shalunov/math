import J821Category
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

variable {s p q r : Fn M} {t : Γ → Fn M}
def moveI (s : Fn M) (n H : N M) := s (cp n H)
def moveII (s : Fn M) (n H a : N M) := s (cp (cp n H) a)
def stepI (s q : Fn M) (n H : N M) := cp H (cp (moveI s n H) (q n))
def stepII (s p : Fn M) (n H : N M) := cp H (cp (p n) (moveII s n H (p n)))
def stateI (s q : Fn M) := iter 0 (stepI s q)
def stateII (s p : Fn M) := iter 0 (stepII s p)
def runI (s q : Fn M) (n : N M) := moveI s n (stateI s q n)
def runII (s p : Fn M) (n : N M) := moveII s n (stateII s p n) (p n)

theorem stI (h : Inside s) (k : Inside q) : Step (stepI s q) :=
  fun d e => e.cp (((FnV.fixed h).call (d.cp e)).cp ((FnV.fixed k).call d))
theorem stII (h : Inside s) (k : Inside p) : Step (stepII s p) :=
  fun d e =>
    let a := (FnV.fixed k).call d
    e.cp (a.cp ((FnV.fixed h).call ((d.cp e).cp a)))

theorem codeI (h : Inside s) (k : FnV A t) (d : Num A i) :
    Num A (fun x => stateI s (t x) (i x)) := by
  apply Num.iter (s:=fun x => stepI s (t x)) (Num.const _) d
  let u := (Num.norm (V.last A)).up
  let v := Num.norm (V.last A.up)
  exact v.cp (((FnV.fixed h).call (u.cp v)).cp (k.up.up.call u))
theorem codeII (h : Inside s) (k : FnV A t) (d : Num A i) :
    Num A (fun x => stateII s (t x) (i x)) := by
  apply Num.iter (s:=fun x => stepII s (t x)) (Num.const _) d
  let u := (Num.norm (V.last A)).up
  let v := Num.norm (V.last A.up)
  let w := k.up.up.call u
  exact v.cp (w.cp ((FnV.fixed h).call ((u.cp v).cp w)))

theorem runID (h : Inside s) (k : FnV A t) :
    FnV A (fun x => runI s (t x)) :=
  let n := Num.norm (V.last A)
  (FnV.fixed h).call (n.cp (codeI h k.up n))
theorem runIID (h : Inside s) (k : FnV A t) :
    FnV A (fun x => runII s (t x)) :=
  let n := Num.norm (V.last A)
  (FnV.fixed h).call ((n.cp (codeII h k.up n)).cp (k.up.call n))

theorem runI_in (h : Inside s) (k : Inside q) : Inside (runI s q) :=
  (runID (A:=base M) h (FnV.fixed k)).internal M.empty
theorem runII_in (h : Inside s) (k : Inside p) : Inside (runII s p) :=
  (runIID (A:=base M) h (FnV.fixed k)).internal M.empty

theorem histI (h : Inside s) (k : Inside q) (n : N M) :
    history (runI s q) q n = stateI s q n :=
  hist_calc (runI_in h k) k (graph_exists (codeI h (FnV.fixed k) (Num.norm (V.root _))))
    (iter_zero _ (stI h k)) (iter_succ _ (stI h k)) n
theorem histII (h : Inside s) (k : Inside p) (n : N M) :
    history p (runII s p) n = stateII s p n :=
  hist_calc k (runII_in h k) (graph_exists (codeII h (FnV.fixed k) (Num.norm (V.root _))))
    (iter_zero _ (stII h k)) (iter_succ _ (stII h k)) n
theorem playsI (h : Inside s) (k : Inside q) : PlaysI s (runI s q) q := by
  intro n; rw [histI h k]; rfl
theorem playsII (h : Inside s) (k : Inside p) : PlaysII s p (runII s p) := by
  intro n; rw [histII h k]; rfl

def Prefix (a b : Fn M) (n : N M) := ∀ i, i < n → a i = b i
theorem stateI_pre (h : Inside s) (k : Inside q) (l : Inside r)
    {n : N M} (e : Prefix q r n) : stateI s q n = stateI s r n := by
  apply D.ind (r:=fun i => Prefix q r i → stateI s q i = stateI s r i) _ _ _ n e
  · apply D.imp
    · obtain ⟨_,rfl⟩ := k.repr; obtain ⟨_,rfl⟩ := l.repr; unfold Prefix; fd
    · exact (codeI h (FnV.fixed k) (Num.norm (V.root _))).eq
        (codeI h (FnV.fixed l) (Num.norm (V.root _)))
  · intro _; exact (iter_zero _ (stI h k)).trans (iter_zero _ (stI h l)).symm
  · intro i ih d
    have a := ih (fun j u => d j (trans u (next _)))
    unfold stateI at *
    rw [iter_succ _ (stI h k),iter_succ _ (stI h l),a,stepI,stepI,d i (next _)]

theorem stateII_pre (h : Inside s) (k : Inside p) (l : Inside r)
    {n : N M} (e : Prefix p r n) : stateII s p n = stateII s r n := by
  apply D.ind (r:=fun i => Prefix p r i → stateII s p i = stateII s r i) _ _ _ n e
  · apply D.imp
    · obtain ⟨_,rfl⟩ := k.repr; obtain ⟨_,rfl⟩ := l.repr; unfold Prefix; fd
    · exact (codeII h (FnV.fixed k) (Num.norm (V.root _))).eq
        (codeII h (FnV.fixed l) (Num.norm (V.root _)))
  · intro _; exact (iter_zero _ (stII h k)).trans (iter_zero _ (stII h l)).symm
  · intro i ih d
    have a := ih (fun j u => d j (trans u (next _)))
    unfold stateII at *
    rw [iter_succ _ (stII h k),iter_succ _ (stII h l),a,stepII,stepII,d i (next _)]

theorem I_causal (h : Inside s) (k : Inside q) (l : Inside r)
    {n : N M} (e : Prefix q r n) : runI s q n = runI s r n :=
  congrArg (moveI s n) (stateI_pre h k l e)

theorem II_causal (h : Inside s) (k : Inside p) (l : Inside r)
    {n : N M} (e : Prefix p r (S n)) : runII s p n = runII s r n := by
  have u := stateII_pre h k l (n:=n) (fun i t => e i (trans t (next _)))
  rw [runII,runII,u,e n (next _)]

end IU821FO

