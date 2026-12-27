import IU611Signals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

variable {o : Bool}
variable (seq : Sequence J R A U h d e)
    (full : ∀ i, N.mem i N.omega → FullAt J i)
include seq full

theorem seenBack (hn : M.mem n M.omega)
    (co : o = true → (M.atPair x n M.one ↔ M.atPair y n M.one))
    (w : Seen M o h x y (M.succ n) a b) : Seen M o h x y n a b := by
  obtain ⟨i,hi⟩ := prefixExists x n
  obtain ⟨j,hj⟩ := prefixExists y n
  obtain ⟨k,hk⟩ := prefixExists x (M.succ n)
  obtain ⟨l,hl⟩ := prefixExists y (M.succ n)
  obtain ⟨f,g,hf,hg,s,t,u⟩ := (seenIff seq (z.infinity.1.2 _ hn) hk hl).mp w
  obtain ⟨p,hp,v⟩ := predRows seq full hn hf x
  apply (seenIff seq hn hi hj).mpr
  cases o
  · obtain ⟨q,hq,w⟩ := predRows seq full hn hg y
    exact ⟨_,_,hp,hq,rfl,v _ Iff.rfl _ _ _ hi hk t,w _ Iff.rfl _ _ _ hj hl u⟩
  change f = g at s
  subst g
  exact ⟨_,_,hp,hp,rfl,v _ Iff.rfl _ _ _ hi hk t,v _ (co rfl) _ _ _ hj hl u⟩

theorem later (hn : M.mem n M.omega) (co : o = true → Tail M x y n)
    (w : Bounds M o h x y n p) (hk : M.mem k M.omega) (s : M.sub n k) :
    Bounds M o h x y k p := by
  suffices ∀ i, M.mem i M.omega → ¬ M.mem i n → Bounds M o h x y i p from
    this _ hk ((natLe hk hn).mpr s)
  refine induct (P:=fun i => ¬ M.mem i n → Bounds M o h x y i p) ?_ ?_ ?_
  · apply L.D.unary;repeat' first | apply boundsD | foStep
  · intro no
    have b := (natLe z.infinity.1.1 hn).mp no
    rw [←subExt b (fun _ m => False.elim (z.empty_spec _ m))]
    exact w
  intro i hi ih no
  by_cases t : M.mem i n
  · rw [(leSucc t hn).resolve_left no]
    exact w
  exact fun _ _ b => ih t _ _ (seenBack seq full hi (fun u => co u _ hi t) b)

def Follow (J : Inclusion N M) (o : Bool) (h x y m : M.obj) (P : N.obj) :=
  ∃ n, M.mem n M.omega ∧ M.sub m n ∧ Bounds M o h x y n (J.up P)

omit seq full zn in
theorem traceFollow (J : Inclusion N M) (o : Bool) (h x y m : M.obj) (G : N.obj) :
    Traceable J G (Follow J o h x y m) := by
  obtain ⟨b,k⟩ := separate (J.up G) (P:=fun p => ∃ n, M.mem n M.omega ∧ M.sub m n ∧
    Bounds M o h x y n p) (by repeat' first | apply boundsD | foStep)
  exact ⟨_,fun _ u => ((k _).trans (and_iff_right (J.mem.mpr u))).symm⟩

end IU611.Fusion
