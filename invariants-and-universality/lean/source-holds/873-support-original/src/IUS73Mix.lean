import IUS73Fubini
/-! Couplings by replacing any internal mask of bit positions. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

def mix (Q : M.obj) (x y : Real M) :=
  tape fun i => if M.mem i.v Q then bit y i else bit x i
def pairMix (Q : M.obj) (t : Real M) := mix Q (arrayTape t) (freshTape t)

theorem mixV {q : Γ → M.obj} (d : V A q) (v : RV A x) (u : RV A y) :
    RV A fun a => mix (q a) (x a) (y a) := by
  let i := Num.norm (V.last A)
  exact FnV.tape (t:=fun a i => if M.mem i.v (q a) then bit (y a) i else bit (x a) i)
    (Num.cond (i.v.mem d.up) (bitD u.up i) (bitD v.up i))

theorem mix_bit (Q : M.obj) (x y : Real M) (i : N M) :
    bit (mix Q x y) i = if M.mem i.v Q then bit y i else bit x i := by
  let n := Num.norm (V.root M)
  have v : Inside (fun j => if M.mem j.v Q then bit y j else bit x j) :=
    graph_exists (Num.cond (n.v.mem (V.const _)) (bitD (RV.const y) n) (bitD (RV.const x) n))
  rw [mix,v.bit_tape]
  split <;> exact bit_bool _ _

def choices (M : Model.{u}) (Q : M.obj) : Slots M where
  f i := if M.mem i.v Q then S (ev i) else ev i
  g i := lo (div2 i)
  hf := by
    let t := Num.norm (V.root M)
    exact graph_exists (Num.cond (t.v.mem (V.const Q)) (t.add t).s (t.add t))
  hg := (compDiv (fun _ => 0)).left.1
  back i := by split <;> simp only [div_odd,div_even,lo_cp]

theorem pair_sample (Q : M.obj) (t : Real M) : pairMix Q t = (choices M Q).sample t := by
  apply Real.by_bit
  intro i
  rw [pairMix,mix_bit,arrayTape,freshTape,Slots.sample_bit,Slots.sample_bit,Slots.sample_bit]
  dsimp only [choices]
  split <;> rfl

theorem mix_fair (Q : M.obj) {P : Real M → Prop} (h : Fair M P) :
    Fair M (fun t => P (pairMix Q t)) := by
  simp only [pair_sample]
  exact ((choices M Q).fair_equiv _).mpr h

theorem mix_pre (Q : M.obj) {P : Real M → Prop} {n : N M} (h : Thin P n) :
    Thin (fun t => P (pairMix Q t)) n := by
  simp only [pair_sample]
  exact (choices M Q).thin_pre h

theorem resampled_fair (i : N M) {P : Real M → Prop} (h : Fair M P) :
    Fair M (fun t => P (resample i (arrayTape t) (freshTape t))) := by
  let s : Slots M := {
    f j := if cp i (hi j) = j then S (ev (hi j)) else ev j
    g j := if hi (div2 j) = 0 then lo (div2 j) else cp i (lo (div2 j))
    hf := by
      let t := Num.norm (V.root M)
      exact graph_exists (Num.cond (((Num.const i).cp t.hi).eq t) (t.hi.add t.hi).s (t.add t))
    hg := by
      let z := (FnV.fixed (compDiv (M:=M) (fun _ => 0)).1).call (Num.norm (V.root M))
      exact graph_exists (Num.cond (z.hi.eq (Num.const 0)) z.lo ((Num.const i).cp z.lo))
    back j := by
      split
      next e => simp only [div_odd,lo_cp,hi_cp,ite_eq_right nz,e]
      next => simp only [div_even,lo_cp,hi_cp,ite_true] }
  have e (t : Real M) : resample i (arrayTape t) (freshTape t) = s.sample t := by
    apply Real.by_bit
    intro j
    rw [resample,Slots.insert_bit,arrayTape,freshTape,Slots.sample_bit,Slots.sample_bit,Slots.sample_bit]
    dsimp only [s,rowSlots]
    split <;> rename_i h₁ <;> simp only [h₁, ite_true, ite_false, oddSlots, evenSlots]
  simp only [e]
  exact (s.fair_equiv _).mpr h

theorem pairV {q : Γ → M.obj} (d : V A q) (h : RV A x) :
    RV A fun t => pairMix (q t) (x t) :=
  mixV d ((evenSlots M).sampleV h) ((oddSlots M).sampleV h)

theorem pair_join (Q : M.obj) (x y : Real M) :
    pairMix Q (join x y) = mix Q x y := by
  rw [pairMix,(split_join _ _).1,(split_join _ _).2]

def EqualOn (I a H Q : M.obj) (t : Real M) :=
  output I a H (arrayTape t) = output I a H (pairMix Q t)

def Full (I a H Q : M.obj) := Fair M (EqualOn I a H Q)

theorem outD (I a H : M.obj) (v : RV A x) : V A (fun t => output I a H (x t)) :=
  (V.const H).rd (vectorV I a v)

theorem equalD (I a H : M.obj) {q : Γ → M.obj} (d : V A q) (v : RV A x) :
    D A (fun t => EqualOn I a H (q t) (x t)) :=
  (outD _ _ _ ((evenSlots M).sampleV v)).eq (outD _ _ _ (pairV d v))

theorem fullD (I a H : M.obj) {q : Γ → M.obj} (d : V A q) :
    D A (fun t => Full I a H (q t)) := by
  apply fairD
  intro Δ B l t u h
  exact equalD _ _ _ (d.pull u) h

def EventuallySame (x y : Real M) := ∃ n, ∀ i, n ≤ i → bit x i = bit y i

theorem sample_same (s : Slots M) {x y : Real M} (h : EventuallySame x y) :
    EventuallySame (s.sample x) (s.sample y) := by
  obtain ⟨n,t⟩ := h
  obtain ⟨m,r⟩ := finite_bound s.hg n
  refine ⟨S m,fun i l => ?_⟩
  rw [Slots.sample_bit,Slots.sample_bit]
  apply t
  apply (total n _).resolve_right
  intro q
  have e := r _ q
  rw [s.back] at e
  exact nlt e (Sle.mp l)

theorem output_same (I a H : M.obj) {x y : Real M} (h : EventuallySame x y) :
    output I a H x = output I a H y := by
  obtain ⟨n,e⟩ := h
  rw [output,output,vector_stable I a x y n e]

theorem pair_same (Q : M.obj) {x y : Real M} (h : EventuallySame x y) :
    EventuallySame (pairMix Q x) (pairMix Q y) := by
  rw [pair_sample,pair_sample]
  exact sample_same _ h

theorem equal_stable (I a H Q : M.obj) : TailStable (EqualOn I a H Q) := by
  intro x y h v
  exact (output_same _ _ _ (sample_same (evenSlots M) h)).symm.trans
    (v.trans (output_same _ _ _ (pair_same Q h)))

theorem disjoint_of_not_full (ad : AD M) {Q : M.obj} (h : ¬Full I a H Q) :
    Fair M (fun t => ¬ EqualOn I a H Q t) :=
  (zero_one ad (P:=EqualOn I a H Q) (fun x => equalD _ _ _ (V.const _) x)
    (equal_stable _ _ _ _)).resolve_left h

theorem freeze (ad : AD M) {Q : M.obj} (h : Full I a H Q) :
    Fair M fun x => Fair M fun y => output I a H x = output I a H (mix Q x y) := by
  have v := sections ad (P:=EqualOn I a H Q) (fun t => equalD _ _ _ (V.const _) t) h
  simpa only [EqualOn,pair_join,(split_join _ _).1] using v
end IU873Support
