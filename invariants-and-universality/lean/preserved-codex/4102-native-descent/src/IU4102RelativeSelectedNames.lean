import IU4102RelativeLimitBase
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def SelectedName (F' i S f m : V) : Prop :=
  ∃ k x p, k ∈ S ∧ val f k x ∧ pair p i x ∧ val F' p m

def selectedNameF (F' i S f m : Nat) : F :=
  ex <| ex <| ex <| both (.mem 2 (S+3)) <| both (valF (f+3) 2 1) <|
    both (pairF 0 (i+3) 1) (valF (F'+3) 0 (m+3))

theorem selectedNameS (s : Nat → V) (F' i S f m : Nat) :
    sat (selectedNameF F' i S f m) s ↔ SelectedName (s F') (s i) (s S) (s f) (s m) := by
  simp only [selectedNameF,SelectedName,exS,andS,sat,valS,pairS,push]

def SelectedNameSet (F' i S f U : V) : Prop :=
  ∀ m, m ∈ U ↔ SelectedName F' i S f m

theorem selectedNameSet (H : ZF V) {w F' i S f : V} {D : V → Prop}
    (hf : graph F' D (el w)) :
    ∃ U, ∀ Z, SelectedNameSet F' i S f Z ↔ Z = U := by
  obtain ⟨U,eu⟩ := sep H w (SelectedName F' i S f)
    (selectedNameF 1 2 3 4 0) (push F' (push i (push S fun _ => f)))
    (by intro; simp only [selectedNameS,push])
  have h : SelectedNameSet F' i S f U := by
    intro m
    refine (eu m).trans (and_iff_right_of_imp ?_)
    rintro ⟨_,_,_,_,_,_,h⟩
    exact (typed hf h).2
  exact ⟨U,fun Z => ⟨fun e => ext H fun m => (e m).trans (h m).symm,fun e => e.symm ▸ h⟩⟩

theorem selectedNamesInclusion {F' E i S T f g U V' : V}
    (u : SelectedNameSet F' i S f U) (v : SelectedNameSet F' i T g V')
    (coverF : ∀ k x, k ∈ S → val f k x → ∃ p m, pair p i x ∧ val F' p m)
    (coverG : ∀ k x, k ∈ T → val g k x → ∃ p m, pair p i x ∧ val F' p m)
    (dictKernel : ∀ x y p q n m, pair p i x → pair q i y → val F' p n → val F' q m →
      (n = m ↔ rel E i x y)) :
    sub U V' ↔ SelectedMatch E i S T f g := by
  constructor
  · intro s k x ks kx
    obtain ⟨p,m,px,pm⟩ := coverF k x ks kx
    have mu := (u m).mpr ⟨k,x,p,ks,kx,px,pm⟩
    obtain ⟨l,y,q,lt,ly,qy,qm⟩ := (v m).mp (s m mu)
    exact ⟨l,y,lt,ly,(dictKernel x y p q m m px qy pm qm).mp rfl⟩
  · intro h n nu
    obtain ⟨k,x,p,ks,kx,px,pn⟩ := (u n).mp nu
    obtain ⟨l,y,lt,ly,xy⟩ := h k x ks kx
    obtain ⟨q,m,qy,qm⟩ := coverG l y lt ly
    have e := (dictKernel x y p q n m px qy pn qm).mpr xy
    exact (v n).mpr ⟨l,y,q,lt,ly,qy,e.symm ▸ qm⟩

theorem selectedNamesEquality (H : ZF V) {w a L C E Q F' i S T f g U V' : V}
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (ia : le i a)
    (u : SelectedNameSet F' i S f U) (v : SelectedNameSet F' i T g V')
    (coverF : ∀ k x, k ∈ S → val f k x → ∃ p m, pair p i x ∧ val F' p m)
    (coverG : ∀ k x, k ∈ T → val g k x → ∃ p m, pair p i x ∧ val F' p m)
    (dictKernel : ∀ x y p q n m, pair p i x → pair q i y → val F' p n → val F' q m →
      (n = m ↔ rel E i x y)) :
    U = V' ↔ SelectedMatch E i S T f g ∧ SelectedMatch E i T S g f := by
  have eq := towerEquiv H tw lad ha ia
  have left := selectedNamesInclusion u v coverF coverG dictKernel
  have right := selectedNamesInclusion v u coverG coverF (E := E) (by
    intro x y p q n m px qy pn qm
    exact ⟨fun e => eq.2.1 y x ((dictKernel y x q p m n qy px qm pn).mp e.symm),
      fun e => ((dictKernel y x q p m n qy px qm pn).mpr (eq.2.1 x y e)).symm⟩)
  exact ⟨fun e => ⟨left.mp (fun _ h => e ▸ h),right.mp (fun _ h => e.symm ▸ h)⟩,
    fun ⟨lr,rl⟩ => ext H fun m => ⟨left.mpr lr m,right.mpr rl m⟩⟩

end IU4102.Native
