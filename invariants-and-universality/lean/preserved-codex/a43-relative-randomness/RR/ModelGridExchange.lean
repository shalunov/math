import RR.ModelExchange
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {c d h n : N M} {f g : Fn M} {F : N M → N M → Prop}

def Outside (d n : N M) := Copies (fun i => i < pow d) n

theorem outside_list (d n : N M) :
    ∃ g, Inside g ∧ Lists (Outside d n) (pow (plus d n)) g := by
  have a : Card (fun i => i < pow d) (pow d) :=
    Lists.card (f:=id) ⟨fun _ _ _ _ t => t,fun j =>
      ⟨fun l => ⟨j,l,rfl⟩,fun ⟨_,l,t⟩ => t ▸ l⟩⟩ (graph_exists (Num.norm (V.root M)))
  have b := copy_count (fun i => i.lt (Num.const _)) a n
  rw [pow,← stretch_assoc] at b
  obtain ⟨t,u⟩ := b
  exact ⟨_,fnVal M t,u⟩

def mixed (F : N M → N M → Prop) (f g : Fn M) (c h d i z : N M) :=
  Level h z ∧ F (change f c h d (lo (g i)) z) (hi (g i))

theorem mixedD (b : SeqDef M F) (a : Inside f) (u : Inside g) (c h d : N M) :
    SeqDef M (mixed F f g c h d) := by
  intro Γ A i j x y
  have t := (FnV.fixed u).call x
  exact (levelD (Num.const _) y).and (b (changeD a c h d t.lo y) t.hi)

def renameGrid (f g : Fn M) (c h d n z : N M) :=
  let i := lo (lo z)
  let w := hi (lo z)
  let j := change f c h d i (hi z)
  cp (index g (pow (plus d n)) (cp j w)) (old f c h i)

def undoGrid (f g : Fn M) (c h d z : N M) :=
  let i := lo (g (lo z))
  let w := hi (g (lo z))
  cp (cp (change f c h d i (hi z)) w) (old f c h i)

theorem rename_inside (a : Inside f) (u : Inside g) (c h d n : N M) :
    Inside (renameGrid f g c h d n) := by
  let z := Num.norm (V.root M)
  have j := changeD a c h d z.lo.lo z.hi
  exact graph_exists (((FnV.fixed (index_in u _)).call (j.cp z.lo.hi)).cp (oldD a c h z.lo.lo))

theorem mixed_total (b : SeqDef M F) (a : Inside f) (u : Inside g)
    (l : ∀ i w, F i w → Level n w) (t : Lists (Level (S d)) (pow (S d)) f)
    (j : Lists (Outside (S d) n) (pow (plus (S d) n)) g) (e : extent c h ≤ d) :
    gridSize (mixed F f g c h (S d)) (pow (plus (S d) n)) =
      stretch (gridSize F (pow (S d))) h := by
  let sz := pow (plus (S d) n)
  let P := Copies (Pairs F (pow (S d))) h
  let Q := Pairs (mixed F f g c h (S d)) sz
  let r := renameGrid f g c h (S d) n
  let s := undoGrid f g c h (S d)
  have y : LocalPred M (Pairs F (pow (S d))) := SeqDef.row (pairsD b) _
  have card := copy_count y (counted y (pairs_bound l _)) h
  have left (x : N M) (p : P x) : s (r x) = x ∧ Q (r x) := by
    obtain ⟨_,z,rfl,⟨i,w,rfl,il,v⟩,zv⟩ := p
    let m := change f c h (S d) i z
    have g₀ := j.recovers (x:=cp m w) ⟨m,w,rfl,(change_spec t e il z).1,l _ _ v⟩
    have v₀ := exchange_twice t e il zv
    simp only [r,s,renameGrid,undoGrid,lo_cp,hi_cp]
    have g₀' := g₀.2
    unfold m at g₀'
    constructor
    · simp only [g₀',lo_cp,hi_cp,v₀.1,v₀.2]
    refine ⟨_,_,rfl,g₀.1,⟨_,rfl⟩,?_⟩
    simp only [g₀',lo_cp,hi_cp,v₀.1]
    exact v
  apply Card.value
  apply card.map (rename_inside a u c h (S d) n)
  · intro x y v w eq
    exact (left _ v).1.symm.trans ((congrArg s eq).trans (left _ w).1)
  intro x
  constructor
  · rintro ⟨i,z,rfl,il,zv,v⟩
    obtain ⟨k,w,o,b,_⟩ := j.has il
    simp only [o,lo_cp,hi_cp] at v
    have q := change_spec t e b z
    have y := exchange_twice t e b zv
    refine ⟨cp (cp (change f c h (S d) k z) w) (old f c h k),
      ⟨_,_,rfl,⟨_,_,rfl,q.1,v⟩,⟨_,rfl⟩⟩,?_⟩
    have h₀ := j.recovers (j.has il)
    have rev := j.1 _ _ h₀.1 il h₀.2
    rw [o] at rev
    simp only [renameGrid,lo_cp,hi_cp,y.1,y.2,rev]
  rintro ⟨i,v,rfl⟩
  exact (left i v).2

end RR.Internal.Rounding
