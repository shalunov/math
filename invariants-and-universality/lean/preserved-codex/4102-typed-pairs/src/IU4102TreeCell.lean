import IU4102TreePathTopology
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

def CellShape (w i x : V) : Prop :=
  (void i → graph x (el w) Bits) ∧
  (∀ j, succ j i → sub x w) ∧
  (lim i → maps x w w)
def MovedMask (U j x y : V) : Prop :=
  ∀ l, l ∈ y ↔ ∃ k, k ∈ x ∧ rel U j k l

def movedMaskF (U j x y : Nat) : F :=
  .all (iffF (.mem 0 (y+1)) (ex (both (.mem 0 (x+2)) (relF (U+2) (j+2) 0 1))))

theorem movedMaskS (s : Nat → V) (U j x y : Nat) :
    sat (movedMaskF U j x y) s ↔
      MovedMask (s U) (s j) (s x) (s y) := by
  simp only [movedMaskF,MovedMask,sat,iffS,exS,andS,relS,push]

def MovedCell (w L W U i x y : V) : Prop :=
  (void i ∧ y = x) ∨ (∃ j, succ j i ∧ MovedMask U j x y) ∨
    (lim i ∧ MovedPath w L W U i x y)

def movedCellF (w L W U i x y : Nat) : F :=
  alt (both (voidF i) (.eq y x)) (alt (ex (both (succF 0 (i+1))
    (movedMaskF (U+1) 0 (x+1) (y+1)))) (both (limF i) (movedPathF w L W U i x y)))

theorem movedCellS (s : Nat → V) (w L W U i x y : Nat) :
    sat (movedCellF w L W U i x y) s ↔
      MovedCell (s w) (s L) (s W) (s U) (s i) (s x) (s y) := by
  simp only [movedCellF,MovedCell,orS,andS,voidS,sat,exS,succS,movedMaskS,limS,movedPathS,push]

theorem SlotBank.maskRead (per : SlotBank w a U) (mask : MovedMask U j x y)
    (kl : rel U j k l) : k ∈ x ↔ l ∈ y := by
  refine ⟨fun kx => (mask l).mpr ⟨k,kx,kl⟩,?_⟩
  intro ly
  obtain ⟨m,mx,ml⟩ := (mask l).mp ly
  exact (per.distinct ml kl) ▸ mx

theorem SlotBank.maskInverse (per : SlotBank w a U)
    (rev : ∀ i l k, rel U' i l k ↔ rel U i k l)
    (ja : j ∈ a) (xw : sub x w) (mask : MovedMask U j x y) : MovedMask U' j y x := by
  intro k
  constructor
  · intro kx
    obtain ⟨l,kl⟩ := per.defined ja (xw k kx)
    exact ⟨l,(per.maskRead mask kl).mp kx,(rev j l k).mpr kl⟩
  · rintro ⟨l,ly,lk⟩
    exact (per.maskRead mask ((rev j l k).mp lk)).mpr ly

theorem TreeAction.cell (H : ZF V) (per : TreeAction w a L W U)
    (trees : AddressTrees w a L W) (ia : i ∈ a) (gx : CellShape w i x) :
    ∃ y, CellShape w i y ∧ ∀ t, MovedCell w L W U i x t ↔ t = y := by
  by_cases zi : void i
  · refine ⟨x,gx,fun t => ⟨?_,fun e => .inl ⟨zi,e⟩⟩⟩
    rintro (⟨_,eq⟩|⟨j,ji,_⟩|⟨li,_⟩)
    · exact eq
    · exact (zi j (succMem ji)).elim
    · exact (li.1 zi).elim
  by_cases si : ∃ j, succ j i
  · obtain ⟨j,ji⟩ := si
    obtain ⟨y,ey⟩ := sep H w (fun l => ∃ k, k ∈ x ∧ rel U j k l)
      (ex (both (.mem 0 2) (relF 3 4 0 1))) (push x (push U fun _ => j))
      (by intro; simp only [exS,andS,sat,relS,push])
    have mask : MovedMask U j x y := fun l => (ey l).trans
      (and_iff_right_of_imp fun ⟨_,_,kl⟩ => (per.types kl).2.2)
    refine ⟨y,⟨fun h => (zi h).elim,fun _ _ l ly => ((ey l).mp ly).1,
      fun li => (li.2 ⟨j,ji⟩).elim⟩,fun t =>
        ⟨?_,fun e => .inr (.inl ⟨j,ji,e.symm ▸ mask⟩)⟩⟩
    rintro (⟨z,_⟩|⟨b,bi,bt⟩|⟨li,_⟩)
    · exact (zi z).elim
    · have eq := predEq H bi ji
      subst b
      exact ext H fun l => (bt l).trans (mask l).symm
    · exact (li.2 ⟨j,ji⟩).elim
  · have li : lim i := ⟨zi,si⟩
    obtain ⟨y,gy,eq⟩ := per.movePath H trees ia li (gx.2.2 li)
    refine ⟨y,⟨fun h => (zi h).elim,fun j ji => (si ⟨j,ji⟩).elim,fun _ => gy⟩,
      fun t => ⟨?_,fun e => .inr (.inr ⟨li,(eq t).mpr e⟩)⟩⟩
    rintro (⟨z,_⟩|⟨j,ji,_⟩|⟨_,path⟩)
    · exact (zi z).elim
    · exact (si ⟨j,ji⟩).elim
    · exact (eq t).mp path

theorem TreeAction.cellReverse (H : ZF V) (per : TreeAction w a L W U)
    (inv : TreeAction w a L W U') (rev : ∀ i l k, rel U' i l k ↔ rel U i k l)
    (trees : AddressTrees w a L W) (ia : i ∈ a) (gx : CellShape w i x)
    (cell : MovedCell w L W U i x y) : MovedCell w L W U' i y x := by
  rcases cell with ⟨zi,rfl⟩|⟨j,ji,mask⟩|⟨li,path⟩
  · exact .inl ⟨zi,rfl⟩
  · exact .inr (.inl ⟨j,ji,per.maskInverse rev (trees.height.1 i ia j (succMem ji))
      (gx.2.1 j ji) mask⟩)
  · exact .inr (.inr ⟨li,(per.pathReverse H inv rev trees ia li (gx.2.2 li) path.1).mp path⟩)


end IU4102.Native
