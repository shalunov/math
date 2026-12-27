import IU611ThinImages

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

def Narrow (M : Sets.{u}) (c r : M.obj) := ∃ f, M.Map f c c ∧
  ∀ x y, M.mem x c → M.mem y c → M.atPair r (M.app f x) (M.app f y) → E0 M x y

theorem orbitRanges (hq : Quotient M c q) (g : M.Map f c a)
    (l : ∀ x y, M.mem x c → M.mem y c → M.app f x = M.app f y → E0 M x y) :
    M.AtMost q (M.power a) := by
  let P := fun b v => ∀ y, M.mem y v ↔ M.mem y a ∧ ∃ i, M.mem i b ∧ M.atPair f i y
  have d : DefRel M P := by apply L.D.binary;unfold P;repeat' foStep
  have ex (b) (_ : M.mem b q) : ∃ v, M.mem v (M.power a) ∧ P b v := by
    obtain ⟨_,h⟩ := separate a (P:=fun y => ∃ i, M.mem i b ∧ M.atPair f i y) (by repeat' foStep)
    exact ⟨_,(z.power_spec ..).mpr (fun _ m => ((h _).mp m).1),h⟩
  obtain ⟨h,m,t⟩ := makeGraph d ex (fun _ _ _ _ _ _ v u =>
    z.ext _ _ (fun i => (v i).trans (u i).symm))
  refine ⟨_,m,?_⟩
  intro b d u v e
  obtain ⟨x,hx,k⟩ := (hq _).mp u
  obtain ⟨y,_,w⟩ := (hq _).mp v
  have j := (t _ u _).mpr ⟨(g.2 _ hx).1,_,(k _).mpr ⟨hx,e0Refl _⟩,(g.2 _ hx).2⟩
  rw [e] at j
  obtain ⟨_,i,mi,eq⟩ := (t _ v _).mp j
  obtain ⟨hi,r⟩ := (w _).mp mi
  exact (orbitEq hx k w).mpr (e0Trans (l _ _ hx hi (val (graph g) eq).2) (e0Symm r))

theorem noNarrow (ad : AD M) (hc : Cantor M c) (sm : M.AtMost t M.omega)
    (mp : M.Map p c t) (k : Kernel M c p r) : ¬ Narrow M c r := by
  obtain ⟨v,q,_,hv,hq,_⟩ := qhc_verified ad
  obtain rfl := z.ext v c (fun x => (hv x).trans (hc x).symm)
  rintro ⟨f,m,l⟩
  obtain ⟨g,hg,u⟩ := compose m mp
  apply noInjectionPower ad hv hq (omegaOrdinal M)
  apply atMostTrans _ (powersMono sm)
  apply orbitRanges hq hg
  intro x y hx hy e
  rw [u _ hx,u _ hy] at e
  exact l _ _ hx hy ((k.2 _ _ (m.2 _ hx).1 (m.2 _ hy).1).mpr e)

end IU611.Fusion
