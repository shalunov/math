import IU631Batch
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

variable {G κ B W : M.obj} {Z : Real M}

/-- A column instruction contains its input time and either zero (record
that input bit on every row) or the successor of its shared word bank. -/
def instr (n w r i : N M) :=
  if i < lo w then look w i else cp n (if i = lo r then 0 else S r)
def write (n w r : N M) := tab (S (lo r)) (instr n w r)
def advance (M : Model.{u}) (G : M.obj) (n w : N M) :=
  write n w (banks M G n (lo w))
def stages (M : Model.{u}) (G : M.obj) := iter 0 (advance M G)
def marker (M : Model.{u}) (G : M.obj) (n : N M) :=
  lo (banks M G n (lo (stages M G n)))
def program (M : Model.{u}) (G : M.obj) := IU823FO.lim (stages M G)

theorem instrFn (hi : Num A i) (hj : Num A j) (hk : Num A k) :
    FnV A (fun t => instr (i t) (j t) (k t)) := by
  unfold FnV instr
  wordsM

theorem advances (M : Model.{u}) (G : M.obj) : Step (advance M G) := by
  intro Γ A i j a b
  have c := banksStep M G a b.lo
  exact c.lo.s.tab (instrFn a b c)

theorem advanceEq (M : Model.{u}) (G : M.obj) (n : N M) :
    stages M G (S n) = write n (stages M G n) (banks M G n (lo (stages M G n))) :=
  iter_succ 0 (advances M G) n

theorem width (M : Model.{u}) (G : M.obj) (n : N M) :
    lo (stages M G (S n)) = S (marker M G n) := by
  rw [advanceEq,write,lo_tab]
  rfl

theorem instruction (M : Model.{u}) (G : M.obj) {n i : N M} (h : i ≤ marker M G n) :
    look (stages M G (S n)) i =
      instr n (stages M G n) (banks M G n (lo (stages M G n))) i := by
  unfold marker at h
  rw [advanceEq,write,look_tab
    ((instrFn (A:=base M) (Num.const _) (Num.const _) (Num.const _)).internal M.empty)
    (ltS.mpr h)]

theorem stageChain (joint : Joint M κ B W Z G) : Chain (stages M G) := by
  have h (n : N M) : lo (stages M G n) ≤ marker M G n := (banksSpec joint _ _).1
  have v (n) : lo (stages M G n) < lo (stages M G (S n)) := by
    rw [width]
    exact ltS.mpr (h _)
  refine ⟨iterationIn (advances M G) 0,v,fun n => ⟨.inr (v n),?_⟩⟩
  intro i hi
  rw [instruction M G (.inr (tll hi (h n))),instr,ite_eq_left hi]

theorem markRead (joint : Joint M κ B W Z G) (n : N M) :
    program M G (marker M G n) = cp n 0 := by
  have h : lo (stages M G n) ≤ marker M G n := (banksSpec joint _ _).1
  have e : marker M G n < lo (stages M G (S n)) := by rw [width]; exact next _
  rw [program,(stageChain joint).readout e,instruction M G (IU823FO.refl _),
    instr,ite_eq_right (nlt h),marker,ite_eq_left rfl]

theorem bankRead (joint : Joint M κ B W Z G) {n i : N M}
    (a : lo (stages M G n) ≤ i) (b : i < marker M G n) :
    program M G i = cp n (S (banks M G n (lo (stages M G n)))) := by
  have e : i < lo (stages M G (S n)) := by rw [width]; exact ltS.mpr (.inr b)
  rw [program,(stageChain joint).readout e,instruction M G (.inr b),instr,ite_eq_right (nlt a)]
  exact congrArg (cp n) (ite_eq_right (ne_of_lt b))

theorem markLarge (joint : Joint M κ B W Z G) (n : N M) : n ≤ marker M G n :=
  ll ((stageChain joint).size n) (banksSpec joint _ _).1

theorem programIn (M : Model.{u}) (G : M.obj) : Inside (program M G) :=
  limInside (iterationIn (advances M G) 0)

theorem late (joint : Joint M κ B W Z G) {i k : N M} (hi : lo (stages M G k) ≤ i) :
    k ≤ lo (program M G i) := by
  have h := stageChain joint
  have found : ∃ t, i < lo (stages M G t) :=
    ⟨S i,tll (next i) (h.size _)⟩
  have de : D (base M) (fun x => i < lo (stages M G (asN M x))) :=
    (Num.const i).lt (((FnV.fixed h.internal).call (Num.norm (V.root M))).lo)
  obtain ⟨u,⟨hu,hit⟩,leastU⟩ := minMem (s:=M.omega)
    (((V.root M).mem (V.const M.omega)).and de) (fun _ z => z.1)
    (by obtain ⟨t,ht⟩ := found; exact ⟨t.v,t.ok,by rwa [asN_v]⟩)
  let t : N M := ⟨u,hu⟩
  rw [show asN M u = t from asN_v t] at hit
  rcases casesN t with t0|⟨n,tn⟩
  · have e : stages M G t = 0 := by rw [t0]; exact iter_zero 0 (advances M G)
    rw [e,lo_zero] at hit
    exact (lt0 i hit).elim
  have a : lo (stages M G n) ≤ i := (total _ _).resolve_right (fun e =>
    leastU n.v (show n < t by rw [tn]; exact next _) ⟨n.ok,by rwa [asN_v]⟩)
  rw [tn,width] at hit
  have kn : k ≤ n := (total _ _).resolve_right fun l =>
    nlt (ll (h.mono (Sle.mpr l)).1 hi) (by rw [width]; exact hit)
  rcases ltS.mp hit with e|e
  · rw [e,markRead joint,lo_cp]; exact kn
  · rw [bankRead joint a e,lo_cp]; exact kn
end IU631FO
