import IU4102FreeWingNear
import IU4102EditRow
import IU4102JointTransport
import IU4102PrivatePatch
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N L W e X p k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ d S b B
  S₀ S₁ D E Y A T Z U U₀ U₁ D₀ D₁ E₀ E₁ Y₀ Y₁ r m n x : V}
variable {priv₀ priv₁ local₀ local₁ : Prop}

/-- Inactive ranks use precisely the visible columns. The split uses
a set closed across the two shared labellings. -/
def ChosenSlot (w I z o N d k S r m : V) : Prop :=
  (r = k ∧ m ∈ S) ∨ (r ≠ k ∧ ∃ q n, q ∈ d ∧ CellPosition w I z o N q r m n)

def chosenSlotF (w I z o N d k S r m : Nat) : F :=
  alt (both (.eq r k) (.mem m S)) (both (.imp (.eq r k) .bot)
    (ex (ex (both (.mem 1 (d+2))
      (cellPositionF (w+2) (I+2) (z+2) (o+2) (N+2) 1 (r+2) (m+2) 0)))))

theorem chosenSlotS (s : Nat → V) (w I z o N d k S r m : Nat) :
    sat (chosenSlotF w I z o N d k S r m) s ↔
      ChosenSlot (s w) (s I) (s z) (s o) (s N) (s d) (s k) (s S) (s r) (s m) := by
  simp only [chosenSlotF,ChosenSlot,orS,andS,exS,sat,cellPositionS,Ne,Not,push]

def Mix (c x y : Prop) : Prop := (c ∧ x) ∨ (¬ c ∧ y)

def mixF (c x y : F) : F := alt (both c x) (both (.imp c .bot) y)

theorem mixS (s : Nat → V) (c x y : F) :
    sat (mixF c x y) s ↔ Mix (sat c s) (sat x s) (sat y s) := by
  simp only [mixF,Mix,orS,andS,sat,Not]

theorem Mix.left {c x y : Prop} (h : c) : Mix c x y ↔ x := by simp [Mix,h]
theorem Mix.right {c x y : Prop} (h : ¬ c) : Mix c x y ↔ y := by simp [Mix,h]

theorem Mix.congr {c c' x x' y y' : Prop} (hc : c ↔ c') (hx : x ↔ x') (hy : y ↔ y') :
    Mix c x y ↔ Mix c' x' y' := by simp only [Mix,hc,hx,hy]

theorem mixedCells (H : ZF V) (rd : RawAddressData w a D) (re : RawAddressData w a E)
    (I z o N d k S : V) :
    ∃ A, RawAddressData w a A ∧ ∀ r m x, r ∈ a →
      (rel A r m x ↔ Mix (ChosenSlot w I z o N d k S r m) (rel D r m x) (rel E r m x)) := by
  let C := ChosenSlot w I z o N d k S
  let P := fun r m x => Mix (C r m) (rel D r m x) (rel E r m x)
  let R := fun r g => fam g (el w) ∧ ∀ m x, val g m x ↔ m ∈ w ∧ P r m x
  have roster (r : V) (ra : r ∈ a) : ∃ g, TypedRoster w r g ∧ ∀ h, R r h ↔ h = g := by
    obtain ⟨g,gg,read⟩ := codedGraph (A := el w) (T := CellShape w r) H ⟨w,fun _ => Iff.rfl⟩
      (P r) (mixF (chosenSlotF 2 3 4 5 6 7 8 9 10 1) (relF 11 10 1 0) (relF 12 10 1 0))
      (push w (push I (push z (push o (push N (push d (push k (push S (push r (push D fun _ => E))))))))))
      (by intros; simp only [P,C,mixS,chosenSlotS,relS,push])
      (by
        intro m mw
        by_cases h : C r m
        · obtain ⟨x,f,rf,mx⟩ := rd.cellAt ra mw
          have relx : rel D r m x := ⟨f,rf,mx⟩
          exact ⟨x,(typed (rd.roster rf) mx).2,fun y => (Mix.left h).trans
            ⟨fun my => rd.cellUnique my relx,fun eq => eq.symm ▸ relx⟩⟩
        obtain ⟨x,f,rf,mx⟩ := re.cellAt ra mw
        have relx : rel E r m x := ⟨f,rf,mx⟩
        exact ⟨x,(typed (re.roster rf) mx).2,fun y => (Mix.right h).trans
          ⟨fun my => re.cellUnique my relx,fun eq => eq.symm ▸ relx⟩⟩)
    have rg : R r g := ⟨graphWiden gg (fun _ _ => trivial),read⟩
    exact ⟨g,gg,fun h => ⟨fun rh => graphValUnique H rh.1 gg fun m x =>
      (rh.2 m x).trans (read m x).symm,fun eq => eq.symm ▸ rg⟩⟩
  obtain ⟨A,ga,ea⟩ := codedGraph (A := el a) (T := fun _ => True) H ⟨a,fun _ => Iff.rfl⟩
    R (both (rankFamF 2 0) (.all (.all (iffF (valF 2 1 0) (both (.mem 1 4)
      (mixF (chosenSlotF 4 5 6 7 8 9 10 11 3 1) (relF 12 3 1 0) (relF 13 3 1 0)))))))
    (push w (push I (push z (push o (push N (push d (push k (push S (push D fun _ => E)))))))))
    (by intros; simp only [R,P,C,rankFamS,andS,sat,iffS,valS,mixS,chosenSlotS,relS,push])
    (by
      intro r ra
      obtain ⟨g,_,eq⟩ := roster r ra
      exact ⟨g,trivial,eq⟩)
  have row {r g : V} (ag : val A r g) : EntryFits w r g := by
    obtain ⟨ra,rg⟩ := (ea r g).mp ag
    obtain ⟨h,gh,eq⟩ := roster r ra
    exact ((eq g).mp rg).symm ▸ gh.fits
  have raw : RawAddressData w a A := ⟨ga,fun _ _ ag => (row ag).1,
    fun _ l _ ag sk => (row ag).2.1 ⟨l,sk⟩,fun _ _ ag => (row ag).2.2⟩
  refine ⟨A,raw,?_⟩
  intro r m x ra
  obtain ⟨g,ag⟩ := total ga ra
  refine (raw.readCell ag).trans ((((ea r g).mp ag).2.2 m x).trans ⟨And.right,fun h => ⟨?_,h⟩⟩)
  rcases h with ⟨_,f,rf,mx⟩|⟨_,f,rf,mx⟩
  · exact (typed (rd.roster rf) mx).1
  exact (typed (re.roster rf) mx).1

/-- Both successor rows choose links by their predecessor slot, uniformly
across all members of every class. -/
theorem mixLinks (H : ZF V) (ki : succ k i) (ra : RawAddressData w a A)
    (rd : RawAddressData w a D) (re : RawAddressData w a E) (S : V) :
    ∃ Y, RawAddressData w a Y ∧ OffSplit i A Y ∧
      ∀ m n, LinkBit Y i m n ↔ Mix (n ∈ S) (LinkBit D i m n) (LinkBit E i m n) := by
  obtain ⟨Y,ry,off,read⟩ := editLinks H ki ra
    (fun m n => Mix (n ∈ S) (LinkBit D i m n) (LinkBit E i m n))
    (mixF (.mem 0 4) (linkBitF 5 6 2 0) (linkBitF 7 6 2 0)) (push S (push D (push i fun _ => E)))
    (by intros; simp only [mixS,sat,linkBitS,push]) (by
      intro no m n
      rintro (⟨_,h⟩|⟨_,h⟩)
      · exact missingLink rd no _ _ h
      exact missingLink re no _ _ h)
  refine ⟨Y,ry,off,?_⟩
  intro m n
  by_cases mn : m ∈ w ∧ n ∈ w
  · exact read _ _ mn.1 mn.2
  refine iff_of_false (fun h => mn (ry.linkIndices ki h)) ?_
  rintro (⟨_,h⟩|⟨_,h⟩)
  · exact mn (rd.linkIndices ki h)
  exact mn (re.linkIndices ki h)

structure SlotMixture (w a I z o N d k i j S b D E Y : V) : Prop where
  raw : RawAddressData w a Y
  cells : ∀ r m x, r ∈ a → r ≠ i → r ≠ j →
    (rel Y r m x ↔ Mix (ChosenSlot w I z o N d k S r m) (rel D r m x) (rel E r m x))
  first : ∀ m n, LinkBit Y i m n ↔ Mix (n ∈ S) (LinkBit D i m n) (LinkBit E i m n)
  second : ∀ m n, LinkBit Y j m n ↔ Mix (n ∈ b) (LinkBit D j m n) (LinkBit E j m n)

theorem slotMixture (H : ZF V) (ki : succ k i) (ij : succ i j)
    (rd : RawAddressData w a D) (re : RawAddressData w a E) (I z o N d S b : V) :
    ∃ Y, SlotMixture w a I z o N d k i j S b D E Y := by
  obtain ⟨A,ra,cells⟩ := mixedCells H rd re I z o N d k S
  obtain ⟨T,rt,off,first⟩ := mixLinks H ki ra rd re S
  obtain ⟨Y,ry,off',second⟩ := mixLinks H ij rt rd re b
  have ne : i ≠ j := by intro eq; subst j; exact noSelfMem H i (succMem ij)
  refine ⟨Y,ry,?_,fun m n => (SameSplit.links (off' i ne) m n).symm.trans (first m n),second⟩
  intro r m x ha ri rj
  exact (relReplace (off' _ rj) _ _).symm.trans
    ((relReplace (off _ ri) _ _).symm.trans (cells r m x ha))

#print axioms slotMixture
end IU4102.Native
