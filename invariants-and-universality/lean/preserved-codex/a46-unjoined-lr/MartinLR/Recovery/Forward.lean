import MartinLR.Recovery.Absolute
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

variable {a : Real M}
theorem forward_cell (a : u ≤ p) (b : v ≤ p) (h : X < p) :
    ∃ Y, Y < p ∧ Box p u v Y X := by
  let G := fun j => first p u v X < step p *ₙ j
  have q : G p := by
    unfold G
    rw [←first_end p u v]
    exact first_strict (llt (zle _) h) a b h (refl _)
  have d : InternalSet G := fun j => (Num.const _).lt (timesD (Num.const _) j)
  obtain ⟨j,l,e⟩ := Machine.least (P:=G) (d (Num.norm (V.root M))) ⟨_,q⟩
  have w := (total j p).resolve_right fun y => e _ y q
  rcases casesN j with rfl | ⟨i,rfl⟩
  · unfold G at l
    rw [times_zero] at l
    exact (lt0 _ l).elim
  have t : step p *ₙ i ≤ first p u v X := (total _ _).resolve_right (e i (next _))
  exact ⟨i,Sle.mp w,le_of_lt l,ll t (ll (first_mono a b (le_of_lt (next _)) (Sle.mpr h))
    (coeff_mono _ _ (le_of_lt (next _)) (le_of_lt (next _))))⟩

theorem move_total (a b x : Real M) : ∃ y, Move a b y x := by
  let G := fun n y => ¬Cell a b y x n
  have d : ChoiceDef M G := fun i z =>
    (cellD (RV.const _) (RV.const _) z (RV.const _) i).neg
  have l (n) : Local n (G n) := by
    intro y t q v
    unfold G Cell at *
    rwa [←rank_agree q]
  apply Classical.byContradiction
  intro h
  obtain ⟨n,g⟩ := bounded_stage d l (fun _ _ v _ w e => w (cell_ancestor v e))
    (fun y => Classical.not_forall.mp (show ¬Move a b y x from fun z => h ⟨y,z⟩))
  obtain ⟨Y,p,e⟩ := forward_cell (le_of_lt (rank_bound a n)) (le_of_lt (rank_bound b n))
    (rank_bound x n)
  obtain ⟨w,_,z⟩ := number_onto p
  change rank (sample w) n = Y at z
  exact g (sample w) (by unfold Cell;rwa [z])

theorem double_lower (r : Real M) (e : X ≤ rank r i) : ev X ≤ rank r (S i) :=
  ll (sum_mono e e) (rank_interval r i).1

theorem separated_aux (e : Strip i r) : ∃ s, Separated (S (S i)) s r := by
  let k := S (S i)
  have t : ev (ev (1:N M)) ≤ rank r k := double_lower r (double_lower r (Sle.mpr e.1))
  have a : S (1:N M) < rank r k := by
    have b : ev (ev (1:N M)) = S (S (S (1:N M))) := by
      unfold ev
      rw [show (1:N M) = S 0 from rfl,ps,p0,ps,ps,p0]
    rw [b] at t
    exact tll (trans (next _) (next _)) t
  have v := trans a (rank_bound r _)
  obtain ⟨w,_,p⟩ := number_onto (trans (next _) v)
  change rank (sample w) k = 1 at p
  have u := strip_mono e (le_of_lt (trans (next _) (next _)))
  refine ⟨sample w,?_,u,?_⟩
  · change Strip k _
    rw [Strip,p]
    exact ⟨next _,v⟩
  change S (rank (sample w) k) < _
  rwa [p]
end Triangle
end MartinLR.Recovery
