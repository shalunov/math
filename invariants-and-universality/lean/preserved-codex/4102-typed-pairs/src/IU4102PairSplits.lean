import IU4102PairCells
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {priv₀ priv₁ local₀ local₁ : Prop}

def PrivateDatum (k D D' : V) : Prop :=
  ∃ m x, rel D k m x ∧ ∀ n, ¬ rel D' k n x

theorem SharedData.symm (data : SharedData D D' k c₀ c₁) :
    SharedData D' D k c₁ c₀ := by
  rintro m n ⟨r,rm,rn⟩ x
  exact (data n m ⟨r,rn,rm⟩ x).symm

variable (dgm : ReadDiagrams w a L W P A G K M C E Q X B D D' J J')
include dgm

theorem ReadDiagrams.commonHit (H : ZF V) (ka : k ∈ a)
    (r : RawBelow D D' k) (cell : SharedData D D' k c₀ c₁)
    (left : SharedLabels w a L W k c₀ priv₀) (right : SharedLabels w a L W k c₁ priv₁)
    (all : ¬ priv₀) : CoversSlots w E J J' k := by
  intro m mw
  obtain ⟨b,bm⟩ := left.limited all m mw
  obtain ⟨n,bn⟩ := total right.labels (typed left.labels bm).1
  have shared : SharedIndex c₀ c₁ m n := ⟨b,bm,bn⟩
  obtain ⟨x,mx⟩ := dgm.lraw.cellAt ka mw
  exact ⟨n,dgm.commonCell H ka r (shared.sameParent left right) mx ((cell m n shared x).mp mx)⟩

theorem ReadDiagrams.missingHit (H : ZF V) (ka : k ∈ a)
    (r : RawBelow D D' k) (s : SimplePrefix E J k)
    (other : PrivateDatum k D D') : ¬ CoversSlots w E J J' k := by
  obtain ⟨m,x,mx,no⟩ := other
  have mw : m ∈ w := by
    obtain ⟨f,df,fx⟩ := mx
    exact (typed (dgm.lraw.roster df) fx).1
  intro cov
  obtain ⟨n,mn⟩ := cov m mw
  obtain ⟨y,ny⟩ := dgm.swap.lraw.cellAt ka (dgm.extent mn).2.2
  exact no n ((dgm.reflectCell H ka r s mn mx ny).symm ▸ ny)

theorem ReadDiagrams.splitTests (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ka : k ∈ a) (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (split : priv₀ ∨ priv₁)
    (pair' : TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D D')
    (s : SimplePrefix E J k)
    (x : priv₀ → PrivateDatum k D D') (y : priv₁ → PrivateDatum k D' D) :
    FirstSplit X R k D D' ∧
      (StrictAt X R B E k D D' ↔ ¬ priv₀) ∧
      (StrictAt X R B E k D' D ↔ ¬ priv₁) ∧
      (ForkAt X R B E k D D' ↔ priv₀ ∧ priv₁) := by
  have r := pair'.1
  have g := pair'.2.1
  have s' : SimplePrefix E J' k :=
    fun i ik f jf => s i ik f ((dgm.commonRead H ka r i ik f).mpr jf)
  have l : CoversSlots w E J J' k ↔ ¬ priv₀ :=
    ⟨fun cov priv => dgm.missingHit H ka r s (x priv) cov,
      dgm.commonHit H ka r g left.common right.common⟩
  have h : CoversSlots w E J' J k ↔ ¬ priv₁ :=
    ⟨fun cov priv => dgm.swap.missingHit H ka r.symm s' (y priv) cov,
      dgm.swap.commonHit H ka r.symm g.symm right.common left.common⟩
  have a₀ := (dgm.covers ka).trans l
  have a₁ := (dgm.swap.covers ka).trans h
  have dx := (typed data.family dgm.left).1
  have ux := (typed data.family dgm.right).1
  have fr : FirstSplit X R k D D' :=
    ⟨dx,ux,dgm.commonPrefix H data ka r,fun eq => by
      obtain ⟨u,v⟩ := (dgm.cuts data ka).mp eq
      exact split.elim (l.mp u) (h.mp v)⟩
  have fr' : FirstSplit X R k D' D :=
    ⟨ux,dx,dgm.swap.commonPrefix H data ka r.symm,fun eq => by
      obtain ⟨v,u⟩ := (dgm.swap.cuts data ka).mp eq
      exact split.elim (l.mp u) (h.mp v)⟩
  exact ⟨fr,⟨fun q' => a₀.mp q'.2.1,fun n =>
      ⟨fr,a₀.mpr n,fun f' => a₁.mp f' (split.resolve_left n)⟩⟩,
    ⟨fun q' => a₁.mp q'.2.1,fun n =>
      ⟨fr',a₁.mpr n,fun f' => a₀.mp f' (split.resolve_right n)⟩⟩,
    ⟨fun q' => ⟨Classical.byContradiction fun n => q'.2.1 (a₀.mpr n),
      Classical.byContradiction fun n => q'.2.2 (a₁.mpr n)⟩,fun p' =>
      ⟨fr,fun f' => a₀.mp f' p'.1,fun f' => a₁.mp f' p'.2⟩⟩⟩


end IU4102.Native
