import IU882OpenTests
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Baire
open Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {p q f : Fn M} {x y z : Real M} {r t : Γ → Real M}

open Machine

def Searchable (P : N M → N M → N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}, Num A i → Num A j → Num A k →
    D A (fun a => P (i a) (j a) (k a))
def seek (P : N M → N M → N M → Prop) (i j : N M) := pick 0 (Smallest (P i j))
theorem seekStep {P : N M → N M → N M → Prop} (d : Searchable P) : Step (seek P) := by
  intro Γ A i j e f
  apply Num.pick (r:=fun a => Smallest (P (i a) (j a)))
  have k := Num.norm (V.last A)
  have l := Num.norm (V.last A.up)
  exact (d e.up f.up k).and (D.allN ((l.lt k.up).imp (d e.up.up f.up.up l).neg))
theorem seek_spec {P : N M → N M → N M → Prop} (d : Searchable P) {n w}
    (e : ∃ m, P n w m) : P n w (seek P n w) := by
  obtain ⟨k,h⟩ := least (d (Num.const _) (Num.const _) (Num.norm (V.root M))) e
  unfold seek
  rw [pick_spec h (fun _ u => u.eq h)]
  exact h.1

def forceOpen (O : Real M) (n w m : N M) :=
  ∀ x, Cylinder (put w m) x → hits O n x

theorem openDef (O : Real M) : Searchable (forceOpen O) := by
  intro Γ A i j k d e f
  apply D.allR
  have r := RV.view (V.last A)
  exact (dCylinder (e.put f).up r).imp (dHitsOpen _ d.up r)

theorem canForce (O : Real M) (h : Dense (hits O)) (n w) : ∃ m, forceOpen O n w m := by
  obtain ⟨x,a,t⟩ := h n (lo w) (basePoint w)
  have b := cyl_ext (basis _) a
  obtain ⟨k,u⟩ := openHits O n x t
  let l := S (plus (lo w) k)
  let m := cutWord x l
  have r : lo w < l := ltS.mpr (leP _ _)
  have q : lo (put w m) = l := by
    unfold m cutWord; rw [size_put,stop,lo_tab,ite_eq_left r]
  have d : Cylinder (put w m) x := by
    intro i hi
    rw [look_put hi]
    split
    next e => exact b i e
    next =>
      rw [q] at hi
      exact own x l i (by rwa [cutWord,lo_tab])
  refine ⟨m,fun y e => u _ ((cyl_agree d e).mono ?_)⟩
  rw [q]; exact le_of_lt (ltS.mpr (leQ _ _))

theorem insideIter {F : N M → N M → N M} (d : Step F) (i : N M) : Inside (iter i F) := by
  apply graph_exists
  apply Num.iter (Num.const _) (by fd)
  apply d <;> fd

theorem baire {E : Real M → Prop} (a : Comeager M E) : ∃ x, E x := by
  obtain ⟨O,h,k⟩ := a
  let P := forceOpen O
  let F := fun n w => put w (seek P n w)
  have d : Step F := fun i j => j.put (seekStep (openDef O) i j)
  let W := iter 0 F
  have s (n) : W (S n) = put (W n) (seek P n (W n)) := iter_succ 0 d n
  have c : Chain W :=
    ⟨insideIter d 0,fun n => by rw [s]; exact grow _ _,fun n => by rw [s]; exact prePut _ _⟩
  have e : Inside (lim W) := by
    obtain ⟨_,r⟩ := c.internal.repr
    unfold lim; rw [r]; apply graph_exists; fw
  refine ⟨tape (lim W),k _ (fun n => ?_)⟩
  apply seek_spec (openDef O) (canForce O h n (W n))
  rw [← s]
  exact fun i hi => (e.bit_tape i).trans (congrArg _ (c.readout hi))
end IU882.Baire
