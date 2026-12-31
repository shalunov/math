import MartinLR.Transfer.Mesh

/-! Coarse completion counts are multiplied by the number of
new suffixes, including at a nonstandard row cut. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

theorem down_ind {P : N M → Prop} (p : LocalPred M P) (a : P h)
    (s : ∀ i, i<h → P (S i) → P i) (l : i≤h) : P i := by
  apply Classical.byContradiction
  intro n
  let Q := fun j => j≤h ∧ ¬P j
  have q : LocalPred M Q := fun j => (j.le (Num.const _)).and (p j).neg
  obtain ⟨j,⟨j',v⟩,z⟩ := maximum (p:=Q) (f:=fun x => x) q
    ⟨S h,fun _ a => ltS.mpr a.1⟩ (graph_exists (Num.norm (V.root M))) ⟨i,l,n⟩
  rcases j' with rfl|j'
  · exact v a
  exact v (s _ j' (not_not.mp (fun n => nlt (z _ ⟨Sle.mpr j',n⟩) (IU823FO.next _))))

def spread (b m h : N M) (f : Fn M) := fun i => f (shrink b m h i)

theorem spread_in (b m h : N M) (d : Inside f) : Inside (spread b m h f) :=
  fnComp (f:=f) (g:=shrink b m h) d (shrink_in b m h)

theorem mul_size (b m h : N M) : volume (b*m) h = volume b h*volume m h := by
  apply D.ind (r:=fun h => volume (b*m) h = volume b h*volume m h) _ _ _ h
  · let i := Num.norm (V.root M)
    exact (volumeD (Num.const _) i).eq
      (timesD (volumeD (Num.const _) i) (volumeD (Num.const _) i))
  · simp only [vol0]; grind
  intro i h
  rw [volS,volS,volS,h]
  grind

theorem repeat_sum (p : Inside f) (q : Inside g)
    (d : ∀ i, i<b → ∀ j, j<m → f (i*m+j) = k*g i) :
    sigma (b*m) f = m*k*sigma b g := by
  rw [←sum_blocks p,←sum_lmul _ q]
  apply sigma_eq (block_in p _) (fnProd (inside_const _) q)
  intro i a
  rw [show m*k*g i=m*(k*g i) by grind]
  exact sigma_eq (shift_in p (i*m)) (inside_const (k*g i)) (n:=m) (d i a)

theorem layers (d : Inside f) (p : i≤h) (l : w<volume (b*m) i) :
    layer h (b*m) (spread b m h f) i w =
      volume m (IU823FO.cut h i) * layer h b f i (shrink b m i w) := by
  let P := fun i => ∀ w, w<volume (b*m) i →
    layer h (b*m) (spread b m h f) i w =
      volume m (IU823FO.cut h i)*layer h b f i (shrink b m i w)
  have u := spread_in b m h d
  have a : LocalPred M P := by
    intro Γ A I i
    let t := Num.norm (V.last A)
    exact D.allN ((t.lt (volumeD (Num.const _) i.up)).imp
      (((layerD h _ u i).up.call t).eq
        (timesD (volumeD (Num.const _) ((Num.const _).cut i.up))
        ((layerD h _ d i).up.call (shrinkD b m i.up t)))))
  refine down_ind a ?_ ?_ p w l
  · intro w _
    have e : IU823FO.cut h h=0 := by simpa only [p0] using cut_plus h (0:N M)
    rw [last_layer _ _ u,last_layer _ _ d,e,vol0,←mul_eq,times_comm,times_one]
    rfl
  intro i v ih w c
  have e : IU823FO.cut h i=S (IU823FO.cut h (S i)) := by
    obtain ⟨t,rfl⟩ := apart (Sle.mpr v)
    rw [cut_plus,sp,←ps,cut_plus]
  rw [←layer_step u _ v,←layer_step d _ v,e,volS]
  apply repeat_sum (shift_in (layer_in _ _ u _) _) (shift_in (layer_in _ _ d _) _)
  intro j q r s
  have y := index_lt c (index_lt q s)
  rw [←size_s] at y
  rw [ih _ y,step c q s]

theorem integral (b m h : N M) (d : Inside f) :
    sigma (volume (b*m) h) (spread b m h f) =
      volume m h*sigma (volume b h) f := by
  have v : (0:N M)<volume (b*m) 0 := by rw [vol0];exact one_pos
  have a := layers d (zle h) v
  have e : IU823FO.cut h 0=h := by simpa only [zp] using cut_plus (0:N M) h
  rwa [e,zero v,first_layer _ _ d,first_layer _ _ (spread_in _ _ _ d)] at a

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
