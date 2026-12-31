import Directed.DisjointTable
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
variable {E H₀ : N M → Real M → Prop} {v L r : N M}
variable {n₁ n₂ n₃ n₄ : Γ → N M}

def assigned (m T i : N M) (x : Real M) := program m T 0 x = S i

theorem assignedD (m T : N M) : ChoiceDef M (assigned m T) :=
  fun i x => ((Num.const T).look ((Num.const 0).cp (cylD x (Num.const m)))).eq i.s

theorem assignedL (m T i : N M) : Local m (assigned m T i) := by
  intro x y l h
  unfold assigned program at *
  rwa [←cyl_eq l]

theorem assigned_disjoint (m T : N M) : Disjoint (assigned m T) := by
  intro i j x a b
  have q := congrArg pred (Eq.trans (Eq.symm a) b)
  rwa [pred_s,pred_s] at q

theorem truncate_pieces (ad : AD M) (g : ChoiceDef M E) (v : Disjoint E) (b : N M) :
    ∃ n, approx (discarded E) (gather E n) b := by
  obtain ⟨U,m,T,h,s⟩ := table_code ad g v b
  let r := fun j => look T (cp 0 j)
  have y : Inside r := graph_exists ((Num.const T).look ((Num.const 0).cp (Num.norm (V.root M))))
  obtain ⟨n,t⟩ := finite_bound y (S (lastWord m))
  refine ⟨n,h.sub ?_⟩
  intro x w
  apply Classical.byContradiction
  intro z
  apply w
  constructor
  · rintro ⟨i,o⟩
    have l : S i ≤ n := ll (.inl ((s x z i).mp o).symm)
      (t (Cyl x m) (ltS.mpr (level_le _ _ ⟨_,rfl⟩)))
    exact ⟨i,Sle.mp l,o⟩
  rintro ⟨i,_,o⟩
  exact ⟨i,o⟩

theorem approx_pieces (ad : AD M) (g : ChoiceDef M E) (v : Disjoint E) (b : N M) :
    ∃ n m T, approx (discarded E) (gather (assigned m T) n) b ∧
      ∀ i, i < n → approx (E i) (assigned m T i) (plus (S (S b)) i) := by
  obtain ⟨n,h⟩ := truncate_pieces ad g v (S b)
  obtain ⟨U,m,T,q,s⟩ := table_code ad g v (plus (S (S b)) n)
  have u := cheaper q (ll (le_of_lt (next _)) (leP _ _))
  refine ⟨n,m,T,h.next (u.sub ?_),fun i l => (cheaper q (monoR _ (le_of_lt l))).sub ?_⟩
  · intro x w
    apply Classical.byContradiction
    intro z
    apply w
    constructor
    · rintro ⟨i,l,t⟩
      exact ⟨i,l,(s x z i).mp t⟩
    rintro ⟨i,l,t⟩
    exact ⟨i,l,(s x z i).mpr t⟩
  exact fun x t => not_not.mp fun y => t (s x y i)

end Predictor

end Directed
