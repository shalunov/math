import MartinLR.Grid.Box
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Layout
variable (L : Layout M)

def InTop (x k : N M) :=
  ∃ i, i < L.depth ∧ ∃ j, j < L.width L.depth ∧
    x = i*L.size + (k*L.width L.depth+j)

def Shared (x y : N M) := ∃ k, k < L.tops ∧ L.InTop x k ∧ L.InTop y k

theorem topD : RelD L.InTop := by
  intro Γ A I J x k
  let i := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  refine D.exN ((i.lt (Num.const _)).and (D.exN ((j.lt (Num.const _)).and ?_)))
  exact x.up.up.eq ((timesD i.up (Num.const _)).add ((timesD k.up.up (Num.const _)).add j))

theorem sharedD : RelD L.Shared := by
  intro Γ A I J x y
  let k := Num.norm (V.last A)
  exact D.exN ((k.lt (Num.const _)).and ((L.topD x.up k).and (L.topD y.up k)))

theorem top_exists (h : a < L.atoms) : ∃ k, k < L.tops ∧ L.InTop a k := by
  obtain ⟨i,hi,r,hr,rfl⟩ := decompose h
  obtain ⟨k,hk,j,hj,rfl⟩ := decompose hr
  exact ⟨k,hk,i,hi,j,hj,rfl⟩

theorem top_unique (h : k < L.tops) (v : b < L.tops)
    (u : L.InTop a k) (z : L.InTop a b) : k = b := by
  obtain ⟨i,_,r,hr,e⟩ := u
  obtain ⟨j,_,t,ht,g⟩ := z
  have s : k*L.width L.depth + r < L.size := index_lt h hr
  have l : b*L.width L.depth + t < L.size := index_lt v ht
  have l' := uniqueIndex s l (e.symm.trans g)
  subst j
  exact uniqueIndex hr ht (cancel (e.symm.trans g))

theorem top_count (h : k < L.tops) :
    sigma L.atoms (fun a => bit (L.InTop a k)) = L.depth * L.width L.depth := by
  let f := fun a => bit (M:=M) (L.InTop a k)
  have u : Inside f := graph_exists (bitD (L.topD (Num.norm (V.root M)) (Num.const _)))
  rw [atoms,←sum_blocks u]
  apply sigma_eq (block_in u _) (inside_const (L.width L.depth))
  intro i hi
  let g := fun j => f (i*L.size+j)
  have v : Inside g := shift_in u _
  let d := L.width L.depth
  let w := fun b => if k = b then d else 0
  have r : Inside w := graph_exists (Num.cond ((Num.const _).eq (Num.norm (V.root M)))
    (Num.const _) (Num.const _))
  have e : sigma L.tops w = d := singleton_sum _ _ _ h
  change sigma (L.tops*d) g = d
  rw [←sum_blocks v]
  apply Eq.trans _ e
  apply sigma_eq (block_in v _) r
  intro b hb
  have v' : Inside (fun j => g (b*d+j)) := shift_in v _
  change sigma d (fun j => g (b*d+j)) = w b
  by_cases z : k = b
  · subst b
    have p : w k = d := ite_eq_left rfl
    rw [p]
    exact (sigma_eq v' (inside_const 1) (n:=d) (fun j hj =>
      bit_eq ⟨i,hi,j,hj,rfl⟩)).trans (times_one _)
  have p : w b = 0 := ite_eq_right z
  rw [p]
  exact (sigma_eq v' (inside_const 0) (n:=d) (fun j hj =>
    bit_ne (fun hk => z (L.top_unique h hb hk ⟨i,hi,j,hj,rfl⟩)))).trans (times_zero _)

theorem share_cost (y : N M) (h : y < L.atoms) :
    L.tops * sigma L.atoms (fun x => bit (L.Shared x y)) ≤ L.atoms := by
  obtain ⟨k,hk,z⟩ := L.top_exists h
  have e : (fun x => bit (M:=M) (L.Shared x y)) =
       fun x => bit (M:=M) (L.InTop x k) := by
    funext x
    have v : L.Shared x y ↔ L.InTop x k := by
      constructor
      · rintro ⟨j,hj,a,b⟩
        rwa [←L.top_unique hj hk b z]
      exact fun a => ⟨k,hk,a,z⟩
    rw [v]
  rw [e,L.top_count hk,atoms,size,width]
  exact Or.inl (by grind)

theorem collisions (n : N M) :
    L.tops * totalWords L.atoms n (fun w => bit (Collision L.Shared n w)) ≤
      n*n*volume L.atoms n :=
  collision_bound L.sharedD L.share_cost n
end Layout

end MartinLR.Grid
