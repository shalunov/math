import MartinLR.Transfer.Cascade

/-! Base-b prefix ranks for all model words. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 170000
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

variable {b₀ w : N M} {p q : Fn M}

def Prefix (b h w i z : N M) :=
  z<volume b i ∧ ∃ r, r<volume b (IU823FO.cut h i) ∧ w=z*volume b (IU823FO.cut h i)+r

theorem prefixD (b h w : N M) : SeqDef M (Prefix b h w) := by
  intro Γ A I J i j
  let a := volumeD (Num.const b) ((Num.const h).cut i)
  let r := Num.norm (V.last A)
  exact (j.lt (volumeD (Num.const b) i)).and (D.exN ((r.lt a.up).and
    ((Num.const w).eq ((timesD j a).up.add r))))

def digit (b : N M) (p : Fn M) (i : N M) :=
  IU823FO.cut (p (S i)) (p i*b)

structure Path (b h w : N M) (p : Fn M) : Prop where
  defined : Inside p
  bound : ∀ i, i≤h → p i<volume b i
  last : p h=w
  next : ∀ i, i<h → digit b p i<b ∧ p (S i)=p i*b+digit b p i

theorem path (v : w<volume b₀ h) : ∃ p, Path b₀ h w p := by
  have e (i) (b : i<S h) : ∃ z, Prefix b₀ h w i z := by
    have d := v
    rw [←restore (ltS.mp b),vol_add] at d
    exact decompose d
  obtain ⟨z,a⟩ := (tabulate (prefixD b₀ h w) (S h)).mp e
  refine ⟨look z,Lottery.look_in _,fun i t => (a i (ltS.mpr t)).1,?_,?_⟩
  · obtain ⟨r,l,g⟩ := (a h (next h)).2
    have c : IU823FO.cut h h = 0 := by simpa only [p0] using cut_plus h (0:N M)
    rw [c,vol0] at l g
    have m : r=0 := (ltS.mp l).resolve_right (lt0 _)
    rw [m,←mul_eq,times_one,←plus_eq,p0] at g
    exact g.symm
  intro i u
  obtain ⟨r,l,g⟩ := (a i (ltS.mpr (le_of_lt u))).2
  obtain ⟨d,s,t⟩ := (a (S i) (ltS.mpr (Sle.mpr u))).2
  have j : volume b₀ (IU823FO.cut h i)=b₀*volume b₀ (IU823FO.cut h (S i)) := by
    obtain ⟨t,rfl⟩ := apart (Sle.mpr u)
    rw [cut_plus,sp,←ps,cut_plus,volS]
  rw [j] at l g
  obtain ⟨b,y,c,h',eq⟩ := decompose l
  have f : look z (S i)=look z i*b₀+b := by
    apply uniqueIndex s h'
    rw [←t,g,eq]
    grind
  unfold digit
  rw [f,←plus_eq,cut_plus]
  exact ⟨y,rfl⟩

def Fits (h b : N M) (f : Fn M) (x y : N M) :=
  ∃ p q, Path b h x p ∧ Path b h y q ∧ ∀ i, i<h →
    Cell (Grid.block (layer h b f (S i)) b (q i))
      (fiber b (layer h b f (S i)) (q i)) (digit b p i) (digit b q i)

theorem follows (r : Trace h b₀ f h z) (v : x<volume b₀ h) (a : u<volume b₀ h)
    (t : 0<read (look z h) x u) : Fits h b₀ f x u := by
  obtain ⟨p,b⟩ := path v
  obtain ⟨q,c⟩ := path a
  let P := fun i => 0<read (look z i) (p i) (q i)
  have e (i) (l : i<h) (a : P (S i)) :
      P i ∧ Cell (Grid.block (layer h b₀ f (S i)) b₀ (q i))
        (fiber b₀ (layer h b₀ f (S i)) (q i)) (digit b₀ p i) (digit b₀ q i) := by
    obtain ⟨s,w⟩ := b.next i l
    obtain ⟨j,y⟩ := c.next i l
    apply r i l _ _ _ _ (b.bound i (le_of_lt l)) (c.bound i (le_of_lt l)) s j
    rwa [←w,←y]
  have d : LocalPred M P :=
    fun i => (Num.const _).lt (((Num.const _).look i).look
      (((FnV.fixed b.defined).call i).cp ((FnV.fixed c.defined).call i)))
  have u : ∀ i, i≤h → P i := by
    intro i a
    apply Classical.byContradiction
    intro no
    let Q := fun i => i≤h ∧ ¬P i
    have g : LocalPred M Q := fun i => (i.le (Num.const _)).and (d i).neg
    obtain ⟨j,⟨j',miss⟩,s⟩ := maximum (p:=Q) (f:=fun x => x) g
      ⟨S h,fun _ a => ltS.mpr a.1⟩ (graph_exists (Num.norm (V.root M))) ⟨i,a,no⟩
    rcases j' with rfl|l
    · apply miss
      unfold P
      rwa [b.last,c.last]
    exact miss (e _ l (not_not.mp (fun z => nlt (s _ ⟨Sle.mpr l,z⟩) (next _)))).1
  exact ⟨p,q,b,c,fun i l => (e _ l (u _ (Sle.mpr l))).2⟩

end Kernel
end CDF
end MartinLR.Transfer

