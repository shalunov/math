import IU13BClockArcs

namespace IU13B1.Clock
open IU13B1.Views
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}


theorem outputs (ar : Arcs M D L R κ H) (pt : Path M D L R p x b)
    (tk : Tracks M H U V b e u v) : frequent M e := by
  have step (j) (hj : M.mem j M.omega) :
      Tick M M.empty κ H (M.app b j) (M.app b (M.succ j)) := by
    have r' := ar.next _ _ (pt.1.2 _ hj).1 (pt.1.2 _ (M.laws.infinity.1.2 _ hj)).1
    rcases pt.2.2 j hj with a'|a'
    · exact (r'.2.mp a'.2).1
    exact (r'.1.mp a'.2).1
  intro i hi
  by_contra bad
  obtain ⟨B,m'⟩ := M.cut κ (push i (push M.omega (push b (M.env M.empty))))
    (fun s => ∃ j k t, M.mem j (s 2) ∧ M.mem (s 1) j ∧ k = M.succ j ∧
       M.atPair (s 3) k t ∧ Reading M (s 4) t (s 0)) (by unfold Reading; sets16410)
  have present (j) (hj : M.mem j M.omega) (ij : M.mem i j) :
      ∃ y, M.mem y B := by
    obtain ⟨y,k',a',_⟩ := step _ hj
    exact ⟨_,(m' _).mpr ⟨k',j,_,_,hj,ij,rfl,(pt.1.2 _ (M.laws.infinity.1.2 _ hj)).2,a'⟩⟩
  obtain ⟨_,m₀⟩ := present _ (M.laws.infinity.1.2 _ hi) ((M.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨y,my,lo⟩ := M.laws.foundation _ (nonempty_set m₀)
  obtain ⟨_,j,_,_,hj,ij,rfl,tj,read⟩ := (m' _).mp my
  obtain rfl := map_at pt.1 tj
  have sj := M.laws.infinity.1.2 _ hj
  have isj := (M.mem_succ j i).mpr (.inl ij)
  obtain ⟨w',kw,rw',dn⟩ := step _ sj
  have no : ¬M.mem (M.app b (M.succ (M.succ j))) H :=
    fun l => bad ⟨_,(tk _ sj).1.mpr l,isj⟩
  have mw := (m' w').mpr ⟨kw,_,_,_,sj,isj,rfl,(pt.1.2 _ (M.laws.infinity.1.2 _ sj)).2,rw'⟩
  exact lo w' (dn no _ read) mw

end IU13B1.Clock
