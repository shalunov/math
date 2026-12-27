import IU222RegularCover

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800

variable {F : N M → Real M → Prop} {m k : N M}

/-- Sum over every canonical binary word of an internally finite
length. Only the model's AD choice for real codes is used. -/
theorem word_union (ad : AD M) (d : ChoiceDef M F)
    (b : ∀ i, Level m i → Thin (F i) (plus k m)) :
    Thin (fun x => ∃ i, Level m i ∧ F i x) k := by
  let Q := fun i E => Level m i → Cost (F i) (plus k m) E
  obtain ⟨G,g⟩ := real_choice ad (P:=Q)
    (fun i x => (levelD (Num.const _) i).imp (costD d i (Num.const _) x)) (by
      intro i
      by_cases v : Level m i
      · obtain ⟨E,h⟩ := b i v
        exact ⟨E,fun _ => h⟩
      exact ⟨unword 0,fun l => (v l).elim⟩)
  let T := fun i w => Mark (entry M G i) (plus k m) w
  have t : SeqDef M T := fun i j => markD (entryD (V.const _) i) (Num.const _) j
  obtain ⟨U,u⟩ := mark_set (fun _ w => IU821FO.combine T m w)
    (combined t (Num.const _) (Num.norm (V.root M)).hi)
  refine ⟨U,(bound_iff _ _).mpr ?_,?_⟩
  · intro n
    let H := fun i => IU821FO.Hit (entry M G i) (plus k m) n
    have e : SeqDef M H := fun i j => hitD (entryD (V.const _) i)
      (Num.const _) (Num.const _) j
    apply sized_cover (m:=m) (hit_count _ _ _) e (fun _ _ h => hit_level h)
      (fun i hi => (bound_iff _ _).mp (g i hi).1 n)
    rintro _ ⟨x,rfl,w,l,h,c⟩
    obtain ⟨i,hi,bw⟩ := (u _ _).mp h
    exact ⟨i,hi,x,rfl,w,l,bw,c⟩
  rintro x ⟨i,hi,h⟩
  obtain ⟨w,v,c⟩ := (g i hi).2 x h
  exact ⟨w,(u _ _).mpr ⟨i,hi,v⟩,c⟩

def Mistake (F : N M → Real M → Prop) (G : M.obj) (m l : N M) (x : Real M) :=
  ∃ i, Level m i ∧ ¬ (F i x ↔ stage (entry M G i) 0 l x)

theorem mistakeD (d : ChoiceDef M F) (G : M.obj) (m l : N M) :
    Region M (Mistake F G m l) := by
  intro Γ A x a
  apply D.exN
  let i := Num.norm (V.last A)
  exact (levelD (Num.const _) i).and ((d i a.up).iff
    (stageD (entryD (V.const _) i) (Num.const _) (Num.const _) a.up)).neg

/-- Simultaneous clopen tests for any definable finite family with a
single input length and a bound on the union of all errors. -/
theorem word_tests (ad : AD M) (d : ChoiceDef M F) (m k : N M) :
    ∃ G l, Thin (Mistake F G m l) k := by
  let T := fun i U => Envelop (F i) U ∧
    Thin (fun x => OpenAt U 0 x ∧ ¬F i x) (plus (S k) m)
  have td : ChoiceDef M T := by
    intro Γ A i x b c
    let y := RV.view (V.last A)
    let z := RV.view (V.last A.up)
    exact (allR ((d b.up y).imp (openD c.up (Num.const _) y))).and
      (thinD (Num.const _) ((openD c.up.up (Num.const _) z).and (d b.up.up z).neg))
  obtain ⟨G,g⟩ := real_choice ad td
    (fun i => outer ad (P:=F i) (fun x => d (Num.const _) x) _)
  let L := fun i x => Env M G i x ∧ ¬F i x
  have h : Thin (fun x => ∃ i, Level m i ∧ L i x) (S k) :=
    word_union ad (fun i x => (envD G i x).and (d i x).neg) (fun i _ => (g i).2)
  let R := fun n x => ∃ i, Level m i ∧ F i x ∧ ¬stage (entry M G i) 0 n x
  have r : ChoiceDef M R := by
    intro Γ A n x b c
    apply D.exN
    let i := Num.norm (V.last A)
    exact (levelD (Num.const _) i).and ((d i c.up).and
      (stageD (entryD (V.const _) i) (Num.const _) b.up c.up).neg)
  have a : AntitoneR R := by
    rintro i j l x ⟨w,t,u,v⟩
    exact ⟨w,t,u,fun e => v (stage_mono l _ e)⟩
  have z (x) : ¬∀ n, R n x := by
    let P := fun i => Level m i ∧ F i x
    let H := fun n i => stage (entry M G i) 0 n x
    have p : LocalPred M P := fun i => (levelD (Num.const _) i).and (d i (RV.const _))
    have t : Bounded P := by
      obtain ⟨b,u⟩ := (level_count m).bounded
      exact ⟨b,fun _ v => u _ v.1⟩
    have e : SeqDef M H := fun n i => stageD (entryD (V.const _) i)
      (Num.const _) n (RV.const _)
    obtain ⟨l,j⟩ := cover_bound p t e (fun i y => (covered _ _ _).mp ((g i).1 x y.2))
    intro bad
    obtain ⟨i,f,u,q⟩ := bad l
    obtain ⟨n,b,v⟩ := j i ⟨f,u⟩
    exact q (stage_mono (.inr b) x v)
  obtain ⟨l,v⟩ := shrink_to_empty ad r a z (S k)
  refine ⟨G,l,(h.either v).sub ?_⟩
  rintro x ⟨i,hi,ne⟩
  by_cases u : F i x
  · exact .inr ⟨i,hi,u,fun t => ne (iff_of_true u t)⟩
  have t : stage (entry M G i) 0 l x :=
    byContradiction (fun b => ne (iff_of_false u b))
  exact .inl ⟨i,hi,stage_open _ t,u⟩

theorem test_transfer {G : M.obj} {l i : N M} {x y : Real M}
     (d : ¬Mistake F G m l x) (e : ¬Mistake F G m l y)
    (a : Agree x y l) (b : Level m i) (h : F i x) : F i y :=
  (not_not.mp (fun t => e ⟨i,b,t⟩) : F i y ↔ stage (entry M G i) 0 l y).mpr
    (stageL _ _ _ x y a ((not_not.mp (fun t => d ⟨i,b,t⟩) :
      F i x ↔ stage (entry M G i) 0 l x).mp h))

end IU222FO.Decode
