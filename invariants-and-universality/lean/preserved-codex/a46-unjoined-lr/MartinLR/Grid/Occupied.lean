import MartinLR.Grid.Uniform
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

def Covers (a x : N M) := ∃ l i, L.Pick a l i ∧
  ∃ j, j < L.width (S l) ∧ x = i*L.width (S l)+j
def Occupied (n w x : N M) :=
  ¬Collision L.Shared n w ∧ ∃ i, i < n ∧ L.Covers (look w i) x

theorem coversD : RelD L.Covers := by
  intro Γ A I J a x
  let l := Num.norm (V.last A)
  let i := Num.norm (V.last A.up)
  let j := Num.norm (V.last A.up.up)
  let b := L.widthD l.up.up.s
  exact D.exN (D.exN ((L.pickD a.up.up l.up i).and (D.exN
    ((j.lt b).and (x.up.up.up.eq ((timesD i.up b).add j))))))

theorem occupiedD (n w : N M) : LocalPred M (L.Occupied n w) := by
  intro Γ A I x
  let i := Num.norm (V.last A)
  exact (collD L.sharedD (Num.const n) (Num.const w)).neg.and
    (D.exN ((i.lt (Num.const _)).and (L.coversD ((Num.const w).look i) x.up)))

theorem merge (e : b*c = m) (v : i < b) (r : j < c) :
    (k*b+i)*c+j = k*m+(i*c+j) ∧ i*c+j < m :=
  ⟨by rw [←e];grind,by rw [←e];exact index_lt v r⟩

theorem within {r : N M} (h : L.Pick a i j) (hk : k < L.width (S i)) (v : r = j*L.width (S i)+k) :
    ∃ t, t < L.tops ∧ L.InTop a t ∧ ∃ y, y < L.width L.depth ∧ r = t*L.width L.depth + y := by
  obtain ⟨hl,hi,z,hz,rfl⟩ := h
  unfold count at hi
  obtain ⟨t,ht,y,hy,rfl⟩ := decompose hi
  have e : volume L.fan (cut L.depth (S i)) * L.width (S i) = L.width L.depth := by
    obtain ⟨u,s⟩ := apart (Sle.mpr hl)
    rw [s,cut_plus,width,width,plus_eq,vol_add]
    exact times_comm _ _
  have m := merge (k:=t) e hy hk
  have p := merge (k:=t) e hy hz
  refine ⟨t,ht,⟨i,hl,_,p.2,?_⟩,_,m.2,v.trans m.1⟩
  rw [p.1]

theorem disjoint {w : N M} (u : ¬Collision L.Shared n w)
    (hi : i < n) (hj : j < n)
    (v : L.Covers (look w i) a) (z : L.Covers (look w j) a) : i = j := by
  obtain ⟨_,_,h,k,hk,e⟩ := v
  obtain ⟨_,_,r,y,hy,m⟩ := z
  obtain ⟨t,ht,g,_,hg,v⟩ := L.within h hk e
  obtain ⟨b,hb,f,_,hf,z⟩ := L.within r hy m
  have eq := uniqueIndex hg hf (v.symm.trans z)
  subst b
  apply anti
  · exact (total i j).resolve_right fun p => u ⟨i,hi,j,p,t,ht,f,g⟩
  exact (total j i).resolve_right fun p => u ⟨j,hj,i,p,t,ht,g,f⟩

theorem cover_bound (h : a < L.atoms) :
    sigma L.size (fun x => bit (L.Covers a x)) ≤ L.width L.depth := by
  obtain ⟨k,hk,e⟩ := L.top_exists h
  let f := fun x => bit (M:=M) (L.Covers a x)
  have u : Inside f := graph_exists (bitD (L.coversD (Num.const _) (Num.norm (V.root M))))
  let d := L.width L.depth
  let w := fun i => if k = i then d else 0
  have r : Inside w := graph_exists (Num.cond ((Num.const _).eq (Num.norm (V.root M)))
    (Num.const _) (Num.const _))
  have eq : sigma L.tops w = d := singleton_sum _ _ _ hk
  change sigma (L.tops*d) f ≤ d
  rw [←sum_blocks u]
  apply ll _ (Or.inl eq)
  apply sigma_mono (block_in u _) r
  intro i hi
  have v := shift_in u (i*d)
  change sigma d (fun j => f (i*d+j)) ≤ w i
  by_cases t : k = i
  · have z : w i = d := ite_eq_left t
    rw [z]
    exact ll (sum_cap v (n:=d) (fun _ _ => bit_cap _)) (Or.inl (times_one _))
  have z : w i = 0 := ite_eq_right t
  rw [z]
  apply ll _ (Or.inl (times_zero d))
  apply sum_cap v
  intro j hj
  apply Or.inl
  apply bit_ne
  rintro ⟨_,_,b,_,c,s⟩
  obtain ⟨p,hp,g,l,hl,m⟩ := L.within b c s
  exact t ((L.top_unique hk hp e g).trans (uniqueIndex hl hj m.symm))

theorem occupancy {w : N M} (h : Box n L.atoms w) :
    sigma L.size (fun x => bit (L.Occupied n w x)) ≤ n * L.width L.depth := by
  let U := fun x i => bit (M:=M) (L.Covers (look w i) x)
  have v : Matrix U := fun x i => bitD (L.coversD ((Num.const _).look i) x)
  have y : sigma L.size (fun x => sigma n (U x)) ≤ n * L.width L.depth := by
    rw [interchange v]
    exact sum_cap (flip_total v _) (fun i hi => L.cover_bound (h.2 _ hi))
  apply ll _ y
  apply sigma_mono (pos_in (L.occupiedD n w)) (v.total _)
  intro x _
  by_cases b : L.Occupied n w x
  · rw [bit_eq b]
    obtain ⟨i,hi,ei⟩ := b.2
    have a : U x i = 1 := bit_eq ei
    exact ll (Or.inl a.symm) (sum_at (v.row _) hi)
  rw [bit_ne b]
  exact zle _

theorem chunk (h : i < L.depth) : L.size*q < L.mean t f i j ↔
    L.width i*q < t * block f (L.width i) j := by
  have p : 0 < L.count i := mul_pos L.topPos (vol_pos L.fanPos _)
  rw [mean,show L.size*q = L.count i*(L.width i*q) from by
    rw [←L.exact_size (le_of_lt h)]
    grind,show ∀ x : N M, t*L.count i*x = L.count i*(t*x) from fun _ => by grind]
  exact ⟨fun e => (total _ _).resolve_left fun r => nlt (mul_lle _ r) e,mul_llt p⟩

theorem chunk_wins :
    L.Win q t f a ↔ ∃ i j, L.Pick a i j ∧
      ∀ k, k < L.fan → L.width i*q < t * block f (L.width i) (j*L.fan+k) := by
  constructor
  · rintro ⟨i,j,h,v⟩
    exact ⟨i,j,h,fun k hk => (L.chunk h.1).mp (v k hk)⟩
  rintro ⟨i,j,h,v⟩
  exact ⟨i,j,h,fun k hk => (L.chunk h.1).mpr (v k hk)⟩
end Layout

end MartinLR.Grid
