import DenseMask824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
namespace Brief824.Degree
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i t : Γ → N M} {f : M.obj}

noncomputable def denseRead (f : M.obj) (a : Real M) :=
  streamReal M (read M f (binary a))

theorem denseReadD (f : M.obj) (b : RV A x) :
    RV A (fun y => denseRead f (x y)) :=
  streamRealD ((V.const f).rd b.bit.graph)

def maskError (f : M.obj) (i t : N M) (a : Real M) :=
  ¬(bit (denseRead f a) i = 1 ↔ Banned t a)

def goodMask (f : M.obj) (k i t : N M) :=
  (∃ n, Local n (Banned t)) ∧ Thin (maskError f i t) (price k i)

theorem maskErrorD (f : M.obj) (u : Num A i) (v : Num A t) (b : RV A x) :
    D A (fun y => maskError f (i y) (t y) (x y)) :=
  (((bitD (denseReadD f b) u).eq (Num.const 1)).iff (bannedD v b)).neg

theorem goodMaskD (f : M.obj) (k : N M) (u : Num A i) (v : Num A t) :
    D A (fun y => goodMask f k (i y) (t y)) := by
  apply D.and
  · apply D.exN
    apply allR
    apply allR
    let a := RV.view (V.last A.up)
    let b := RV.view (V.last A.up.up)
    exact (agreeD a.up b (Num.norm (V.last A)).up.up).imp
      ((bannedD v.up.up.up a.up).imp (bannedD v.up.up.up b))
  · apply D.exR
    let e := RV.view (V.last A)
    let l := (Num.const k).add u.s
    apply D.and (boundD e l.up)
    apply allR
    let a := RV.view (V.last A.up)
    exact (maskErrorD f u.up.up v.up.up a).imp (openD e.up l.up.up a)

noncomputable def chosenMask (f : M.obj) (k i : N M) := minim (goodMask f k i)

theorem chosenMaskD (f : M.obj) (k : N M) (u : Num A i) :
    Num A (fun y => chosenMask f k (i y)) :=
  minD (P:=fun y => goodMask f k (i y)) (goodMaskD f k u.up (Num.norm (V.last A)))

include h
theorem denseRead_correct (m : codedMap M.toSets f) (a : Real M) :
    binary (denseRead f a) = M.app f (binary a) := by
  obtain ⟨C,d,p⟩ := m.1
  have i := (d _).mpr (bit_graph_real h a)
  have y : read M f (binary a) = M.app f (binary a) :=
    pick_spec (p:=M.atPair f (binary a)) (p.2 _ i).2 (fun _ b => (h.fmap p b).2.symm)
  rw [denseRead,y]
  exact graph_streamReal (M:=M) h ((d _).mp (p.2 _ i).1)

theorem chosenMask_good (dc : DC M) (m : codedMap M.toSets f) (k i : N M) :
    goodMask f k i (chosenMask f k i) := by
  obtain ⟨p,c,g⟩ := m.2
  obtain ⟨q,cq,e⟩ := as_event h (P := fun x => eval M.toSets p x x i.v)
    (at_fixed h (given h c) ⟨i.v,i.ok⟩) (fun _ _ => Iff.rfl)
  have eq (a : Real M) : event M.toSets q (binary a) ↔ bit (denseRead f a) i = 1 := by
    refine (e _ (bit_graph_real h a)).trans ((g _ _ (bit_graph_real h a) i.ok).symm.trans ?_)
    change M.app (M.app f (binary a)) i.v = M.one ↔ _
    rw [← denseRead_correct h m a]
    change M.app (graphOf _) i.v = M.one ↔ _
    rw [bit_graph_read h _ i]
    exact ⟨fun r => N.ext r,fun r => congrArg N.v r⟩
  obtain ⟨t,b,l⟩ := event_mask h dc cq (price k i)
  have u : goodMask f k i t := ⟨l,b.sub fun a r => fun s => r ((eq a).symm.trans s)⟩
  exact (min_spec (P:=goodMask f k i) (fun w => goodMaskD f k (Num.const _) w) ⟨t,u⟩).1
end Brief824.Degree
