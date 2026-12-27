import LN8111Branches

/-! Visibility of the actual first successful word and its numerical
and real readouts on the specified isolated domain. -/
open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8111DC.LN
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}
variable {r : Real M} {q w n : N M} {p : Plays M} {f : Fn M}

open IU823FO.Machine (Smallest)
variable {X : M.obj} {z : M.obj}

theorem long_visible (σ : (plays M).Sigma X) (h : Thin r) (q w i v : N M) :
    Visible X (fun z => Long r z q w i v) :=
  (visible_const σ (Pre w v)).and σ
    ((visible_const σ (i < lo v)).and σ (stage_visible σ h q v))

theorem least_family (r : Real M) (q w i : N M) :
    FamilyD (fun v z => Smallest (Long r z q w i) v) := by
  intro Γ A j a v g
  apply D.and (longD (RV.const r) g (Num.const q) (Num.const w) (Num.const i) v)
  apply D.allN
  let k := Num.norm (V.last A)
  exact (k.lt v.up).imp (longD (RV.const r) g.up (Num.const q) (Num.const w)
    (Num.const i) k).neg

theorem least_visible (σ : (plays M).Sigma X) (h : Thin r) (q w i v : N M) :
    Visible X (fun z => Smallest (Long r z q w i) v) := by
  apply (long_visible σ h q w i v).and σ
  apply visible_all σ (R:=fun j z => j < v → ¬Long r z q w i j)
  · exact fun j g => (j.lt (Num.const v)).imp
      (longD (RV.const r) g (Num.const q) (Num.const w) (Num.const i) j).neg
  exact fun j => (visible_const σ (j < v)).imp σ ((long_visible σ h q w i j).neg σ)

theorem least_selected (d : Isolated r z q w) (i : N M) :
    Smallest (Long r z q w i) (selected r z q w i) :=
  min_spec (P:=Long r z q w i) (fun m => longD (RV.const _) (V.const _)
    (Num.const _) (Num.const _) (Num.const _) m) (d.2 i)

theorem read_visible (σ : (plays M).Sigma X) (h : Thin r) (q w i : N M)
    {R : N M → Prop} (d : LocalPred M R) :
    Visible X (fun z => Isolated r z q w ∧ R (isolatedBranch r z q w i)) := by
  have v : Visible X (fun z => ∃ j, Smallest (Long r z q w i) j ∧ R (look j i)) := by
    apply visible_ex σ (R:=fun j z => Smallest (Long r z q w i) j ∧ R (look j i))
    · exact fun j g => (least_family r q w i j g).and (d (j.look (Num.const i)))
    exact fun j => (least_visible σ h q w i j).and σ (visible_const σ (R (look j i)))
  apply ((isolated_visible σ h q w).and σ v).congr
  intro z
  constructor
  · rintro ⟨b,j,m,e⟩
    rw [m.eq (least_selected b i)] at e
    exact ⟨b,e⟩
  exact fun a => ⟨a.1,_,least_selected a.1 i,a.2⟩

theorem from_visible {P : M.obj → Prop}
    (t : ∀ {X}, (plays M).Sigma X → Visible X P) :
    (plays M).Borel (fun p => P (addr p)) :=
  fun _ σ => ⟨_,(t σ).has,fun p => event_at (t σ).1 p⟩

theorem branch_digit (h : Thin r) (q w i j : N M) :
    (plays M).Borel (fun p => Isolated r (addr p) q w ∧
      isolatedBranch r (addr p) q w i = j) :=
  from_visible (P:=fun z => Isolated r z q w ∧ isolatedBranch r z q w i = j)
    (fun σ => read_visible σ h q w i (R:=fun n => n = j) (fun a => a.eq (Num.const j)))

def output (r : Real M) (z : M.obj) (q w : N M) := realOf (isolatedBranch r z q w)

theorem output_bit (h : Thin r) (q w i j : N M) :
    (plays M).Borel (fun p => Isolated r (addr p) q w ∧
      bit (output r (addr p) q w) i = j) := by
  apply from_visible (P:=fun z => Isolated r z q w ∧ bit (output r z q w) i = j)
  intro X σ
  apply (read_visible σ h q w i (R:=fun n => bool (lo n) = j)
    (fun a => a.lo.bool.eq (Num.const j))).congr
  intro z
  have u : Inside (isolatedBranch r z q w) :=
    (isolatedBranchD (A:=base M) (RV.const _) (V.const _) (Num.const _) (Num.const _)).internal M.empty
  rw [output,realOf,(left_in u).bit_tape,leftSeq]

end IU8111DC.LN
