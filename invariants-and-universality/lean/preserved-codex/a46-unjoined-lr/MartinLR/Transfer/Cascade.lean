import MartinLR.Transfer.Trace

/-! Construct the full trace of conditional couplings by internal
induction. No externally finite list of model rows is used. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 155000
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

variable {b₀ : N M}

theorem layer_in (h b : N M) (d : Inside f) (i) : Inside (layer h b f i) :=
  block_in d _

theorem layer_pos (d : Inside f) (b : 0<b₀)
    (q : ∀ j, j<volume b₀ h → 0<f j) (u : i≤h)
    (v : j<volume b₀ i) : 0<layer h b₀ f i j := by
  let w := volume b₀ (IU823FO.cut h i)
  have l := vol_pos b (IU823FO.cut h i)
  have z := index_lt v l
  rw [←vol_add,restore u] at z
  exact tll (q _ z) (sum_at (shift_in d (j*w)) l)

theorem layer_step (d : Inside f) (b : N M) (a : i<h) :
    Grid.block (layer h b f (S i)) b = layer h b f i := by
  obtain ⟨t,e⟩ := apart (Sle.mpr a)
  rw [e]
  unfold layer
  funext j
  rw [cut_plus,sp,←ps,cut_plus,block_block d,volS]

theorem one_sum (d : Inside f) : sigma 1 f = f 0 := by
  change sigma (S 0) f = _
  rw [sigmaS d,sigma0 d,zp]

theorem first_layer (h b : N M) (_d : Inside f) :
    layer h b f 0 0 = sigma (volume b h) f := by
  have e : IU823FO.cut h 0=h := by simpa only [zp] using cut_plus (0:N M) h
  unfold layer Grid.block
  rw [e,←mul_eq,times0]
  simp only [←plus_eq,zp]

theorem last_layer (h b : N M) (d : Inside f) :
    layer h b f h = f := by
  have e : IU823FO.cut h h=0 := by simpa only [p0] using cut_plus h (0:N M)
  funext j
  unfold layer Grid.block
  rw [e,vol0,one_sum (shift_in d _),←mul_eq,times_one,←plus_eq,p0]

theorem save (n z w : N M) :
    ∃ z', look z' (S n) = w ∧ ∀ i, i≤n → look z' i = look z i := by
  let f := fun i => if i=S n then w else look z i
  let i := Num.norm (V.root M)
  have d : Inside f := graph_exists
    (Num.cond (i.eq (Num.const _)) (Num.const _) ((Num.const _).look i))
  refine ⟨tab (S (S n)) f,?_,?_⟩
  · rw [look_tab d (next _)]
    exact ite_eq_left rfl
  intro j b
  have l := ltS.mpr b
  rw [look_tab d (IU823FO.trans l (next _))]
  exact ite_eq_right (ne_of_lt l)

theorem start (h b : N M) (d : Inside f) :
    ∃ z, Stage h b f (sigma (volume b h) f) 0 z := by
  let T := sigma (volume b h) f
  obtain ⟨w,e⟩ := encode (H:=fun _ _ => T) (fun _ _ => Num.const _) 1
  obtain ⟨z,_,p⟩ := save 0 (tab 1 (fun _ => w)) 0
  have u : look z 0=w := (p _ (refl _)).trans (look_tab (inside_const _) one_pos)
  refine ⟨z,fun i a => (lt0 i a).elim,1,one_pos,readD _,?_,?_⟩
  · rw [vol0,u]
    intro i a
    rw [one_sum (Block.Table.row (readD _) _),e _ _ a one_pos]
    exact times_comm _ _ |>.trans (times_one _) |>.symm
  rw [vol0,u]
  intro j a
  have q : Inside (fun i => read w i j) :=
    graph_exists ((Num.const _).look ((Num.norm (V.root M)).cp (Num.const _)))
  have b' := ltS.mp a
  have r : j=0 := b'.resolve_right (lt0 _)
  rw [one_sum q,e _ _ one_pos a,r,first_layer _ _ d]
  change T = 1*1*T
  grind


theorem advance (d : Inside f) (b : 0<b₀)
    (q : ∀ j, j<volume b₀ h → 0<f j) (a : n<h)
    (p : Stage h b₀ f T n z) :
    ∃ z', Stage h b₀ f T (S n) z' := by
  obtain ⟨r,k,w⟩ := p
  let G := layer h b₀ f (S n)
  have t : Inside G := layer_in h b₀ d _
  have y : ∀ i, i<volume b₀ n → 0<Grid.block G b₀ i := by
    unfold G
    rw [layer_step d _ a]
    exact fun _ i => layer_pos d b q (le_of_lt a) i
  obtain ⟨l,g,c,e,s⟩ := clear_den (block_in t b₀) y
  rw [←layer_step d b₀ a] at w
  have v := compose w e t c s
  obtain ⟨w',j⟩ := encode v.defined (volume b₀ n*b₀)
  obtain ⟨z',new,old⟩ := save n z w'
  refine ⟨z',?_,k*l,?_⟩
  · intro i hi
    rcases ltS.mp hi with rfl|u
    · rw [new,old _ (refl _)]
      intro x y r s a₁ b₁ c₁ d₁ p
      rw [j _ _ (index_lt a₁ c₁) (index_lt b₁ d₁)] at p
      exact support w.defined e t a₁ c₁ b₁ d₁ p
    rw [old _ (le_of_lt u),old _ (Sle.mpr u)]
    exact r _ u
  rw [volS,show b₀*volume b₀ n = volume b₀ n*b₀ from times_comm _ _,new]
  exact congr v (readD w') j

/-- The end matrix has the prescribed signed law after all rows.
Every intermediate conditional cell is certified by the same trace. -/
theorem build (d : Inside f) (b : 0<b₀) (q : ∀ j, j<volume b₀ h → 0<f j) :
    ∃ z k, Trace h b₀ f h z ∧
      Law (volume b₀ h) k (sigma (volume b₀ h) f) f (read (look z h)) := by
  let T := sigma (volume b₀ h) f
  have u : ∀ n, n≤h → ∃ z, Stage h b₀ f T n z := by
    apply D.ind (r:=fun n => n≤h → ∃ z, Stage h b₀ f T n z)
    · let i := Num.norm (V.root M)
      exact (i.le (Num.const _)).imp
        (D.exN (stageD h b₀ d T i.up (Num.norm (V.last (base M)))))
    · exact fun _ => start h b₀ d
    intro i ih a
    obtain ⟨z,p⟩ := ih (le_of_lt (Sle.mp a))
    exact advance d b q (Sle.mp a) p
  obtain ⟨z,r,k,p⟩ := u h (refl _)
  rw [last_layer h b₀ d] at p
  exact ⟨z,k,r,p⟩

end Kernel
end CDF
end MartinLR.Transfer

