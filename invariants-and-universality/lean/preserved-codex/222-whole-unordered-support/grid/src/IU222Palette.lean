import IU222PenaltyCut
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

def palette (B : N M → Real M → N M) (r : Real M) :=
  tape (fun t => if B (lo t) r = hi t then 1 else 0)

theorem paletteD (u : Indices M B) : SignalD M (palette B) := by
  intro Γ A r v
  let t := Num.norm (V.last A)
  exact FnV.tape (Num.cond ((u t.lo v.up).eq t.hi) (Num.const _) (Num.const _))

theorem palette_eq (u : Indices M B) (v : ∀ i r, B i r ≤ z)
    (w : Agree (palette B r) (palette B s) (cp n z)) (l : i < n) :
    B i r = B i s := by
  have g (r : Real M) :
      Inside (fun t => if B (lo t) r = hi t then (1:N M) else 0) := by
    let t := Num.norm (V.root M)
    exact graph_exists (Num.cond ((u t.lo (RV.const _)).eq t.hi) (Num.const _) (Num.const _))
  have a := w (cp i (B i r)) (cp_lt (by rw [IU823FO.comm i,IU823FO.comm n]; exact tll (strictR _ l) (monoL _ (v i r))))
  unfold palette at a
  have f : (1:N M) ≠ 0 := Ne.symm (ne_of_lt (next 0))
  apply byContradiction; intro e
  rw [(g r).bit_tape,(g s).bit_tape,lo_cp,hi_cp,ite_eq_left rfl,ite_eq_right (Ne.symm e)] at a
  simp only [IU823FO.bool,ite_eq_right f] at a
  exact f a

theorem palette_partition {F H : Charge M} (f : Additive M F) (g : Additive M H)
    (q : Region M Q) (h : AtDepth P X Y j Q) (u : Indices M B) (v : ∀ i r, B i r ≤ z)
    (e : ∀ i, Known P X Y j (B i)) (n : N M)
    (w : ∀ D, Region M D → AtDepth P X Y j D → (∀ s, D s → Q s) →
      ∀ r, D r → (∀ s, D s → ∀ i, i < n → B i s = B i r) → Under (F D) (H D)) :
    Under (F Q) (H Q) := by
  obtain ⟨b,l⟩ := (level_count (cp n z)).bounded
  let J := fun r => Cyl (palette B r) (cp n z)
  have t : IndexD M J := fun r => cylD (paletteD u r) (Num.const _)
  apply charge_partition f g q t (n:=b) (fun r _ => .inr (l _ ⟨_,rfl⟩))
  intro a _
  let R := fun r => Q r ∧ J r = a
  by_cases p : ∃ r, R r
  · obtain ⟨r,d⟩ := p
    have y : AtDepth P X Y j R := by
      refine ⟨fun r z => h.1 _ z.1,fun r s m n x y => and_congr (h.2 _ _ m n x y) ?_⟩
      have c : palette B r = palette B s := by
        unfold palette
        congr 1
        funext i
        rw [e _ _ _ m n x y]
      unfold J; rw [c]
    exact w R (fun r => (q r).and ((t r).eq (Num.const _))) y (fun _ => And.left) r d
      (fun s a _ b => palette_eq u v (cyl_agree (a.2.trans d.2.symm)) b)
  have a : R = fun _ => False := funext fun r => propext (iff_of_false (fun d => p ⟨r,d⟩) id)
  change Under (F R) (H R)
  rw [a]; exact exact_under (fun k => .inl ((f.empty k).trans (g.empty k).symm))

end Stopping
end IU222FO.Decode
