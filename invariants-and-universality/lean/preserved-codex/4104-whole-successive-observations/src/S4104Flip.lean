import S4104Finite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace IU4104.Successive
open IU4102 IU4103 IU4103.Form IU4101 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ K P j m z o : V}

variable {x y b c d i n J : V}

def FlipBit (J o n x i c : V) := Bits c ∧
  ∃ b, val x i b ∧ (b ≠ c ↔ Mask J o n i)
def Flip (w J o x n y : V) :=
  RealTape w y ∧ ∀ i c, val y i c → FlipBit J o n x i c

def flipBitF (J o n x i c : Nat) : F :=
  both (binaryF c) (ex (both (valF (x+1) (i+1) 0)
    (iffF (.imp (.eq 0 (c+1)) .bot) (maskF (J+1) (o+1) (n+1) (i+1)))))
def flipF (w J o x n y : Nat) : F :=
  both (binaryGraphF w y) (.all (.all (.imp (valF (y+2) 1 0)
    (flipBitF (J+2) (o+2) (n+2) (x+2) 1 0))))
theorem flipBitS (s : Nat → V) (J o n x i c : Nat) :
    sat (flipBitF J o n x i c) s ↔ FlipBit (s J) (s o) (s n) (s x) (s i) (s c) := by
  simp only [flipBitF,FlipBit,binaryS,exS,andS,iffS,valS,maskS,sat,push,Not,Ne]
  rfl
theorem flipS (s : Nat → V) (w J o x n y : Nat) :
    sat (flipF w J o x n y) s ↔ Flip (s w) (s J) (s o) (s x) (s n) (s y) := by
  simp only [flipF,Flip,RealTape,binaryGraphS,andS,flipBitS,valS,sat,push]
  rfl

theorem toggleBit (H : ZF V) (hz : void z) (s : succ z o) (r : Bits b) (P : Prop) :
    ∃ c, Bits c ∧ (b ≠ c ↔ P) := by
  by_cases t : P
  · rcases bitsCases H hz s r with rfl|rfl
    · exact ⟨o,.inr ⟨_,hz,s⟩,iff_of_true (zeroNe hz s) t⟩
    exact ⟨z,.inl hz,iff_of_true (Ne.symm (zeroNe hz s)) t⟩
  exact ⟨b,r,iff_of_false (fun e => e rfl) t⟩

theorem toggleUnique (H : ZF V) (hz : void z) (s : succ z o)
    (r : Bits b) (t : Bits c) (u : Bits d) (l : b ≠ c ↔ b ≠ d) : c = d := by
  rcases bitsCases H hz s r with e|e <;> rcases bitsCases H hz s t with f|f <;>
    rcases bitsCases H hz s u with g|g <;> rw [e,f,g] at l <;> rw [f,g] <;>
    first | rfl | exact (l.mp (zeroNe hz s) rfl).elim | exact (l.mpr (zeroNe hz s) rfl).elim |
      exact (l.mp (Ne.symm (zeroNe hz s)) rfl).elim | exact (l.mpr (Ne.symm (zeroNe hz s)) rfl).elim

theorem flipUniqueBit (H : ZF V) (hz : void z) (s : succ z o) (gx : RealTape w x)
    (a : FlipBit J o n x i c) (e : FlipBit J o n x i d) : c = d := by
  obtain ⟨t,b,p,h⟩ := a
  obtain ⟨u,b',p',h'⟩ := e
  have eq := unique gx p' p
  subst b'
  exact toggleUnique H hz s (typed gx p).2 t u (h.trans h'.symm)

theorem flipTape (H : ZF V) (hz : void z) (s : succ z o) (gx : RealTape w x) (J n : V) :
    ∃ y, ∀ y', Flip w J o x n y' ↔ y' = y := by
  obtain ⟨y,gy,e⟩ := makeGraph (A:=el w) (B:=Bits) H ⟨w,fun _ => Iff.rfl⟩
    (FlipBit J o n x) (ex (both (pairF 1 2 0) (flipBitF 3 4 5 6 2 0)))
    (push J (push o (push n fun _ => x)))
    (by intros; simp only [exS,andS,pairS,flipBitS,push])
    (fun _ _ _ h => h.1) (by
      intro i iw
      obtain ⟨b,ib⟩ := total gx iw
      obtain ⟨c,bc,l⟩ := toggleBit H hz s (typed gx ib).2 (Mask J o n i)
      have a : FlipBit J o n x i c := ⟨bc,b,ib,l⟩
      exact ⟨c,fun d => ⟨fun v => flipUniqueBit H hz s gx v a,fun t => t.symm ▸ a⟩⟩)
  refine ⟨y,fun y' => ⟨?_,fun t => t.symm ▸
    (show Flip w J o x n y from ⟨gy,fun i c p => ((e _ _).mp p).2⟩)⟩⟩
  rintro ⟨g,h⟩
  apply graphEq H g gy
  intro i c
  rw [e]
  refine ⟨fun l => ⟨(typed g l).1,h _ _ l⟩,?_⟩
  rintro ⟨iw,u⟩
  obtain ⟨b,ib⟩ := total g iw
  exact (flipUniqueBit H hz s gx (h i b ib) u) ▸ ib

theorem flipEzero (masks : Masks w J o) (gx : RealTape w x)
    (nw : n ∈ w) (r : Flip w J o x n y) : Ezero w x y := by
  obtain ⟨k,kw,l⟩ := masks.1 _ nw
  refine ⟨k,kw,fun i iw p b => ?_⟩
  obtain ⟨c,ic⟩ := total r.1 iw
  obtain ⟨_,d,id',e⟩ := r.2 i c ic
  have eq : d = c := Classical.byContradiction fun h => p (l i (e.mp h))
  subst d
  exact ⟨fun t => (unique gx id' t) ▸ ic,fun t => (unique r.1 ic t) ▸ id'⟩

theorem flipAll (H : ZF V) (masks : Masks w J o) (gx : RealTape w x)
    (gy : RealTape w y) (v : Ezero w x y) : ∃ n, n ∈ w ∧ Flip w J o x n y := by
  obtain ⟨k,kw,u⟩ := v
  obtain ⟨A,d⟩ := sep H k (Different x y) (differentF 1 2 0) (push x fun _ => y)
    (by intro; simp only [differentS,push])
  obtain ⟨n,nw,e⟩ := masks.2 _ kw A (fun _ a => ((d _).mp a).1)
  refine ⟨n,nw,gy,fun i c ic => ?_⟩
  have iw := (typed gy ic).1
  obtain ⟨b,ib⟩ := total gx iw
  refine ⟨(typed gy ic).2,b,ib,?_⟩
  rw [e,d]
  constructor
  · intro bc
    have ik : i ∈ k := Classical.byContradiction fun h => bc (unique gy ((u _ iw h b).mp ib) ic)
    exact ⟨ik,b,c,ib,ic,bc⟩
  rintro ⟨_,d',e',id',ie',t⟩
  rwa [unique gx ib id',unique gy ic ie']

theorem flipList (H : ZF V) (hz : void z) (s : succ z o)
    (masks : Masks w J o) (gx : RealTape w x) :
    ∃ f, graph f (el w) (RealTape w) ∧
      (∀ n y, val f n y ↔ n ∈ w ∧ Flip w J o x n y) ∧
      ∀ y, (∃ n, val f n y) ↔ RealTape w y ∧ Ezero w x y := by
  obtain ⟨f,g,e⟩ := makeGraph (A:=el w) (B:=RealTape w) H ⟨w,fun _ => Iff.rfl⟩
    (Flip w J o x) (ex (both (pairF 1 2 0) (flipF 3 4 5 6 2 0)))
    (push w (push J (push o fun _ => x)))
    (by intros; simp only [exS,andS,pairS,flipS,push])
    (fun _ _ _ t => t.1) (fun n _ => flipTape H hz s gx J n)
  refine ⟨f,g,e,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨n,t⟩
    obtain ⟨nw,v⟩ := (e _ _).mp t
    exact ⟨v.1,flipEzero masks gx nw v⟩
  rintro ⟨gy,l⟩
  obtain ⟨n,nw,r⟩ := flipAll H masks gx gy l
  exact ⟨n,(e _ _).mpr ⟨nw,r⟩⟩
end IU4104.Successive
