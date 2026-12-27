import C862Diagonal
import C862Covers
import C862Stable
import K852Transport

/-! Equation (8.2) with the actual fair-coin quantifier on every internal
relation. Stability is used at the fixed high base, not at a tape-dependent
choice of base. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Client
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge IU881.Freeze
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

def Stable (M : Model.{u}) (f : M.obj) :=
  ∃ c : Real M, ∀ x, TLe c x → StableAt f x

theorem stable_sections {L W f coin : M.obj} (ad : AD M) (c : IU851.Fair M coin)
    (m : Martin M L) (g : Maps M (Deg M) (Deg M) f)
    (p : Pushes M (Deg M) L (Deg M) W f) (s : Stable M f) (H : M.obj) :
    ∃ a : Real M, ∀ x, TLe a x →
      IU851.AEEqual M coin (IU851.hit M (Deg M) W H)
        (IU851.col M H (read M f (degree x))) := by
  obtain ⟨b,Z,z,u,d⟩ := diagonal_rows ad c m g p H
  obtain ⟨k,t⟩ := s
  refine ⟨join b k,fun x hx => ?_⟩
  have a := t x ((join_r _ _).trans hx)
  obtain ⟨E,e,v,w⟩ := null_of_fair ad c
    (P:=fun r => obs f x r = read M f (degree x))
    (fun r => (obsV f (RV.const x) r).eq (V.const _)) a
  refine ⟨_,IU851.borel_union z e,IU852FO.null_union c.1 z e u v,fun y hy ne => ?_⟩
  obtain ⟨r,rfl⟩ := (C_spec _).mp hy
  have nz := fun h => ne ((IU851.mem_cup _ _ _).mpr (.inl h))
  have en := w r (fun h => ne ((IU851.mem_cup _ _ _).mpr (.inr h)))
  have l : TLe (join b r) (join x r) :=
    join_le (((join_l _ _).trans hx).trans (join_l _ _)) (join_r _ _)
  have q := d r nz _ l
  unfold obs at en
  rw [en] at q
  rw [IU851.mem_hit,IU851.mem_col,and_iff_right hy,and_iff_right hy]
  exact q.symm

theorem stable_commutes_with_coin {L W f coin : M.obj} (ad : AD M)
    (c : IU851.Fair M coin) (m : Martin M L)
    (g : Maps M (Deg M) (Deg M) f) (p : Pushes M (Deg M) L (Deg M) W f)
    (s : Stable M f) (H : M.obj) :
    IU851.Often M W fun y =>
      IU851.AEEqual M coin (IU851.hit M (Deg M) W H) (IU851.col M H y) := by
  obtain ⟨G,h⟩ := IU851.good_section_set c.1 (Deg M) W H
  refine ⟨G,?_,fun y t => ((h y).mp t).2⟩
  apply (p G (fun _ t => ((h _).mp t).1)).mpr
  apply (m _ (inv_sub _ _ _)).mpr
  obtain ⟨a,t⟩ := stable_sections ad c m g p s H
  refine ⟨a,fun x hx => ?_⟩
  have k := (deg_spec _).mpr ⟨x,rfl⟩
  exact (inv_spec _ _ _ _).mpr ⟨k,(h _).mpr ⟨g.2 _ k,t x hx⟩⟩

theorem stable_commutes {L W f : M.obj} (ad : AD M) (m : Martin M L)
    (g : Maps M (Deg M) (Deg M) f) (p : Pushes M (Deg M) L (Deg M) W f)
    (s : Stable M f) : IU851.Commutes M (Deg M) W := by
  obtain ⟨coin,c,_⟩ := IU851.Join.fair_existsUnique ad
  exact ⟨coin,c,fun H _ => stable_commutes_with_coin ad c m g p s H⟩

theorem stable_represents {L W f : M.obj} (ad : AD M) (m : Martin M L)
    (w : Ultra M (Deg M) W) (g : Maps M (Deg M) (Deg M) f)
    (p : Pushes M (Deg M) L (Deg M) W f) (s : Stable M f) :
    ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ W :=
  representation_from_commutation ad w (stable_commutes ad m g p s)

theorem strict_predecessor_representation {L : M.obj} (ad : AD M)
    (nf : ¬ failureCode M) (l : Ultra M (Deg M) L) (m : Martin M L) :
    ∀ W, Strict M (Deg M) L (Deg M) W →
      ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ W := by
  intro W s
  obtain ⟨f,g,p⟩ := s.2.1
  exact stable_represents ad m s.1 g p (strict_stable ad nf l m s g p)

theorem exclude_escape {L : M.obj} (ad : AD M)
    (nf : ¬ failureCode M) (l : Ultra M (Deg M) L) (m : Martin M L) :
    ¬ PredecessorEscape M L :=
  (no_escape_iff ad l m).mpr (strict_predecessor_representation ad nf l m)

end IU862.Client
end
