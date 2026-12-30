import FirstJump.Internal.Estimates.Refine

/-! Same-grid estimates. Internal time and dyadic precision are separate
parameters throughout. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}
variable {T : Real M → Real M} {t : Frame M} {q : Selector M}
  {n d : N M} {x : Real M}

namespace Frame

def block (t : Frame M) (j : N M) : Frame M :=
  ⟨t.R,t.B,t.U,_,t.cr,t.cm,t.cu,fair j,t.D,t.v,t.addr⟩

theorem Legal.block' (g : t.Legal T q) (j : N M) : (t.block j).Legal T q :=
  ⟨g.decode,g.code,g.width⟩

def atDepth (t : Frame M) (H : N M → Real M → N M → Fn M) (d : N M) :=
  t.block (pos (Coding.Internal.plan H) d)

def cellSum (t : Frame M) (H : N M → Real M → N M → Fn M)
    (n : N M) (x : Real M) (d : N M) :=
  (t.atDepth H d).history universeSet 0 (first H d n t.level x)

def mean (t : Frame M) (H : N M → Real M → N M → Fn M)
    (n : N M) (x : Real M) (q : Selector M) (d : N M) :=
  sample t.cr t.cu (plus t.level (pos (Coding.Internal.plan H) d)) q (t.cellSum H n x d)

theorem entry_full (t : Frame M) (φ : Kernel M) (i j : N M) :
    t.entry universeSet φ i j =
    (fun s => φ (point t.cr i) (point t.ct s) (t.addr (t.v (point t.cr i)) j)) :=
  funext fun _ => ite_eq_left trivial

theorem cell_eq (t : Frame M) (H : N M → Real M → N M → Fn M)
    (n : N M) (x : Real M) (d i j : N M) :
    t.cellSum H n x d i j =
      if t.D (point t.cr i) then
        mass (fair (pos (Coding.Internal.plan H) d))
          (column H d n t.level (t.addr (t.v (point t.cr i)) j) x (point t.cr i))
      else 0 := by
  simp only [cellSum,history,atDepth,block,stretch_zero]
  erw [entry_full]
  rfl

theorem post_eq (h : GridDef H) (t : Frame M) (d n : N M) (x : Real M) :
    (t.atDepth H d).history universeSet 0 (positive H d n t.level x) =
      t.cellSum H n x (S d) := by
  funext i j
  rw [cell_eq,late_prefix h]
  simp only [history,atDepth,block,stretch_zero]
  erw [entry_full]
  rfl

theorem pre_eq (h : GridDef H) (t : Frame M) (d n : N M) (x : Real M) :
    (t.atDepth H d).history universeSet 0 (negative H d n t.level x) =
      fun i j => stretch (t.cellSum H n x d i j) (width (Coding.Internal.plan H) d) := by
  funext i j
  rw [cell_eq]
  simp only [history,atDepth,block,stretch_zero]
  erw [entry_full]
  by_cases g : t.D (point t.cr i)
  · rw [ite_eq_left g,ite_eq_left g]
    exact early_prefix h d n _ _ _
  rw [ite_eq_right g,ite_eq_right g,zero_stretch]

theorem post_score (h : GridDef H) (t : Frame M) (d n : N M) (x : Real M) (q : Selector M) :
    (t.atDepth H d).score universeSet q 0 (width (Coding.Internal.plan H) d)
      (positive H d n t.level x) = t.mean H n x q (S d) := by
  unfold score mean
  rw [post_eq h,(clock h).advance,comm (pos (Coding.Internal.plan H) d)]
  rfl

theorem pre_score (h : GridDef H) (g : t.Legal T q) (d n : N M) (x : Real M) :
    let f := t.mean H n x q d
    let a := (t.atDepth H d).score universeSet q 0 (width (Coding.Internal.plan H) d)
      (negative H d n t.level x)
    f ≤ a ∧ a ≤ f := by
  let p := pos (Coding.Internal.plan H) d
  let w := width (Coding.Internal.plan H) d
  let f := t.mean H n x q d
  let a := (t.atDepth H d).score universeSet q 0 w (negative H d n t.level x)
  have v : Matrix (t.cellSum H n x d) :=
    (g.block' p).histD (univR M) (firstD h d n t.level x) _
  have z : select t.cr t.cu q (fun i j => stretch (t.cellSum H n x d i j) w) =
      fun i j => stretch (select t.cr t.cu q (t.cellSum H n x d) i j) w := by
    funext i j
    unfold select
    split
    · rfl
    exact (zero_stretch _).symm
  have y : a.num = stretch f.num w := by
    unfold a score
    rw [pre_eq h]
    change stretch (norm₁ t.R t.U (select t.cr t.cu q
      (fun i j => stretch (t.cellSum H n x d i j) w))) q.k = _
    rw [z,norm₁_scale (v.select' _ _ _),stretch_swap]
    rfl
  have e : a.exp = plus f.exp w := by
    change plus t.cr.width (plus t.cu.width (plus t.level (plus w p))) =
      plus (plus t.cr.width (plus t.cu.width (plus t.level p))) w
    rw [comm w p]
    simp only [add_assoc]
  have u : f.At a.exp a.num := by rw [e,y];exact (Dyad.own _).up _
  exact ⟨(u.le (Dyad.own a)).mpr (refl _),((Dyad.own a).le u).mpr (refl _)⟩

end Frame
end FirstJump.Internal.Estimates
