import CohenInternal.SearchFailure
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

def Extension (B : Real M) (j w v : N M) :=
  Pre w v ∧ lo w < lo v ∧ stage B j (lo v) (sample v)

theorem extensionD (B : Real M) (j : Num C I) (w : Num C J)
    {L : Γ → N M} (v : Num C L) :
    D C (fun a => Extension B (I a) (J a) (L a)) :=
  (D.pre w v).and ((w.lo.lt v.lo).and (stageD (RV.const _) j v.lo (sampleD v)))

theorem extension_exists (b : Dense B) (j w : N M) : ∃ v, Extension B j w v := by
  obtain ⟨x,h,v,t,k⟩ := b j w
  have l : lo v ≤ lo (put w v) := by
    rw [size_put,stop];split
    · exact refl _
    next g => exact .inr (ltS.mpr ((total _ _).resolve_right g))
  refine ⟨_,prePut w v,grow w v,v,l,t,fun i y => ?_⟩
  rw [sample_bit,look_put (tll y l)]
  split
  next u => exact (h _ u).symm.trans (k _ y)
  rfl

def nextDense (B : Real M) (j w : N M) := minim (Extension B j w)

theorem nextDense_step (B : Real M) : Step (nextDense B) := by
  intro Γ C I J i j
  exact minD (extensionD B i.up j.up (Num.norm (V.last C)))

theorem dense_meets (b : Dense B) (w : N M) : ∃ R, InCyl R w ∧ AllOpen B R := by
  let f := iter w (nextDense B)
  have m (j) : Extension B j (f j) (f (S j)) := by
    rw [show f (S j) = nextDense B j (f j) from iter_succ _ (nextDense_step B) j]
    exact (min_spec (fun z => extensionD B (Num.const j) (Num.const _) z)
      (extension_exists b _ _)).1
  have d : Inside f := graph_exists (Num.iter (s:=fun _ => nextDense B)
    (Num.const w) (Num.norm (V.root M))
    (nextDense_step B (Num.norm (V.last _).up) (Num.norm (V.last _))))
  have a : Chain f := ⟨d,fun j => (m j).2.1,fun j => (m j).1⟩
  have u : Inside (lim f) := by
    let i := Num.norm (V.root M)
    exact graph_exists (((FnV.fixed d).call i.s).look i)
  have e (i) : InCyl (tape (lim f)) (f i) := by
    intro j l
    rw [u.bit_tape,a.readout l]
  refine ⟨_,by simpa only [show f 0 = w from iter_zero _ (nextDense_step B)] using e 0,fun j => ?_⟩
  exact stage_open _ (stageL _ _ _ _ _ ((sample_mem _).same (e (S j))) (m j).2.2)

end CohenWords.Internal
