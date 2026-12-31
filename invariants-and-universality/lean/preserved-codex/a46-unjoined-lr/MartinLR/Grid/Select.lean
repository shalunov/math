import MartinLR.Grid.Energy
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

theorem uniqueIndex (h : j < m) (v : y < m) (e : i*m+j = x*m+y) : i = x := by
  apply anti
  · exact (total i x).resolve_right fun t => nlt (e.symm ▸ leP _ _ : i*m ≤ x*m+y)
      (index_lt t v)
  · exact (total x i).resolve_right fun t => nlt (e ▸ leP _ _ : x*m ≤ i*m+j)
      (index_lt t h)

theorem decompose (h : a < n*m) : ∃ i, i < n ∧ ∃ j, j < m ∧ a = i*m+j := by
  apply D.ind (r:=fun n => a < times n m → ∃ i, i < n ∧ ∃ j, j < m ∧ a = times i m+j) _ _ _ n h
  · let z := Num.norm (V.root M)
    refine ((Num.const a).lt (timesD z (Num.const m))).imp (D.exN ?_)
    let w := Num.norm (V.last (base M))
    refine (w.lt z.up).and (D.exN ?_)
    let y := Num.norm (V.last (base M).up)
    exact (y.lt (Num.const _)).and ((Num.const _).eq
      ((timesD w.up (Num.const _)).add y))
  · rw [times0]
    exact fun h => (lt0 _ h).elim
  intro i ih e
  rw [timesS,plus_eq] at e
  rcases total (times i m) a with g|g
  · obtain ⟨v,rfl⟩ := apart g
    rw [plus_eq] at e
    exact ⟨i,ltS.mpr (refl _),v,by grind only,rfl⟩
  · obtain ⟨k,hk,t⟩ := ih g
    exact ⟨k,ltS.mpr (le_of_lt hk),t⟩

theorem bit_mono {p r : Prop} (h : p → r) : bit (M:=M) p ≤ bit r := by
  by_cases hp : p
  · rw [bit_eq hp,bit_eq (h hp)]
    exact refl _
  rw [bit_ne hp]
  exact zle _

theorem bit_cap (p : Prop) : bit (M:=M) p ≤ 1 := by
  by_cases h : p
  · rw [bit_eq h]; exact refl _
  rw [bit_ne h];exact zle _

theorem shift_in (u : Inside f) (c : N M) : Inside (fun i => f (c+i)) :=
  graph_exists ((FnV.fixed u).call ((Num.const _).add (Num.norm (V.root M))))

namespace Layout
variable (L : Layout M)

def atoms := L.depth * L.size

def Pick (a l i : N M) := l < L.depth ∧ i < L.count (S l) ∧
  ∃ j, j < L.width (S l) ∧ a = l*L.size+(i*L.width (S l)+j)

def Win (q t : N M) (f : Fn M) (a : N M) :=
  ∃ l i, L.Pick a l i ∧ Wins (L.size*q) L.fan (L.children t f l i)

variable {J I X : Γ → N M} {F : Γ → Fn M}
theorem pickD (x : Num A X) (l : Num A J) (i : Num A I) :
    D A (fun z => L.Pick (X z) (J z) (I z)) := by
  refine (l.lt (Num.const _)).and ((i.lt (L.countD l.s)).and (D.exN ?_))
  let j := Num.norm (V.last A)
  let w := L.widthD l.up.s
  exact (j.lt w).and (x.up.eq ((timesD l.up (Num.const L.size)).add ((timesD i.up w).add j)))

theorem winD (q t : N M) (u : FnV A F) (x : Num A X) :
    D A (fun z => L.Win q t (F z) (X z)) := by
  refine D.exN (D.exN ?_)
  let i := Num.norm (V.last A.up)
  let l := (Num.norm (V.last A)).up
  exact (L.pickD x.up.up l i).and
    (winsD (Num.const _) (Num.const _) (L.childrenD t u.up.up l i))

theorem win_in (q t : N M) (u : Inside f) : Inside (fun i => bit (M:=M) (L.Win q t f i)) :=
  graph_exists (bitD (L.winD q t (FnV.fixed u) (Num.norm (V.root M))))

theorem win_count (u : Inside f) (q t : N M) :
    sigma L.depth (L.hits (L.size*q) t f) ≤
      sigma L.atoms (fun i => bit (L.Win q t f i)) := by
  let W : Fn M := fun i => bit (L.Win q t f i)
  have w : Inside W := L.win_in q t u
  rw [atoms,←sum_blocks w]
  apply sigma_mono (L.hits_in _ _ u) (block_in w _)
  intro l hl
  let b := L.width (S l)
  let p := L.count (S l)
  let r := L.hit (L.size*q) t f l
  let g := fun j => W (l*L.size+j)
  have ig : Inside g := graph_exists ((FnV.fixed w).call ((Num.const _).add (Num.norm (V.root M))))
  have ir : Inside r := L.hit_in _ _ u _
  change b*sigma p r ≤ sigma L.size g
  have e : p*b = L.size := L.exact_size (Sle.mpr hl)
  rw [←sum_lmul b ir,←e,←sum_blocks ig]
  apply sigma_mono (fnProd (inside_const b) ir) (block_in ig b)
  intro i hi
  change sigma b (fun _ => r i) ≤ sigma b (fun j => g (i*b+j))
  apply sigma_mono (inside_const _) (shift_in ig _)
  intro j hj
  exact bit_mono (fun h => ⟨l,i,⟨hl,hi,j,hj,rfl⟩,h⟩)

theorem win_mono (u : Inside f) (v : Inside g) (z : ∀ j, j < L.size → f j ≤ g j)
    (w : L.Win q t f a) : L.Win q t g a := by
  obtain ⟨l,i,h,h'⟩ := w
  refine ⟨l,i,h,fun j hj => tll (h' _ hj) ?_⟩
  apply mul_lle
  apply sigma_mono (shift_in u _) (shift_in v _)
  intro k hk
  apply z
  have e : i*L.fan+j < L.count l := by rw [L.countS h.1];exact index_lt h.2.1 hj
  exact (L.exact_size (le_of_lt h.1)) ▸ index_lt e hk

end Layout

end MartinLR.Grid
