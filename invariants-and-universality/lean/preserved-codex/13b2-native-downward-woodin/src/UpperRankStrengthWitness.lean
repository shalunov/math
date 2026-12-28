import UpperRankFullElementary

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H : M.obj} (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v
local notation "S" => rankSets h v

/-- An original Woodin strength witness can be read in the actual rank
segment as soon as its transitive target belongs there. The graph and
the canonical hierarchy fragment then belong there automatically. -/
theorem actual_bounded_strength_witness
    {θ δ A c l : (V).obj} {F N j : M.obj}
    (θκ : M.mem θ.val κ) (ordθ : M.Ordinal θ.val)
    (δθ : M.mem δ.val θ.val) (lδ : M.mem l.val δ.val)
    (LF : levels M θ.val F) (trN : M.isTrans N) (Nr : M.mem N (M.app H κ))
    (el : Elementary M (M.app F θ.val) N j)
    (aθ : M.mem A.val (M.app F θ.val)) (cθ : M.mem c.val (M.app F θ.val))
    (fixed : ∀ i, M.mem i c.val → M.app j i = i)
    (jump : M.mem l.val (M.app j c.val))
    (lower : M.sub (M.app F l.val) N)
    (agree : ∀ x, M.mem x (M.app F l.val) → (M.mem x A.val ↔ M.mem x (M.app j A.val))) :
    ∃ G Y e, levels V θ G ∧ (V).isTrans Y ∧
      Elementary V ((V).app G θ) Y e ∧
      (V).mem A ((V).app G θ) ∧ (V).mem c ((V).app G θ) ∧
      (∀ i, (V).mem i c → (V).app e i = i) ∧ (V).mem l ((V).app e c) ∧
      (V).sub ((V).app G l) Y ∧
      ∀ x, (V).mem x ((V).app G l) → ((V).mem x A ↔ (V).mem x ((V).app e A)) := by
  have lt : M.mem l.val θ.val := ordθ.1 _ δθ _ lδ
  have tr := v.trans h.1.1 (at_top _ _)
  obtain ⟨G,gL,rd⟩ := rank_levels_down h v θ θκ
  have reads (i : (V).obj) (hi : (V).mem i ((V).succ θ)) :
      ((V).app G i).val = M.app F i.val :=
    (rd i hi).trans (v.agree LF h.1.1 (below_top θκ) hi)
  have atθ := reads θ (at_top _ _)
  have atl := reads l (below_top lt)
  let X : (V).obj := (V).app G θ
  let Y : (V).obj := ⟨N,Nr⟩
  have Xr : M.mem (M.app F θ.val) (M.app H κ) :=
    atθ ▸ X.property
  let e : (V).obj := ⟨j,rank_map_mem h v Xr Nr el.1⟩
  have elm : Elementary M X.val Y.val e.val := by
    change Elementary M ((V).app G θ).val N j
    rwa [atθ]
  have am : (V).mem A X := by
    change M.mem A.val ((V).app G θ).val
    rwa [atθ]
  have cm : (V).mem c X := by
    change M.mem c.val ((V).app G θ).val
    rwa [atθ]
  have ee (i : (V).obj) (hi : (V).mem i X) :
      ((V).app e i).val = M.app j i.val := map_app_val h v elm.1 i hi
  refine ⟨G,Y,e,gL,fun x hx y hy => trN _ hx _ hy,
    (original_elementary_iff h v X Y e).mpr elm,am,cm,?_ ,?_ ,?_ ,?_⟩
  · intro i ic
    have iX : (V).mem i X := by
      change M.mem i.val ((V).app G θ).val
      rw [atθ]
      exact LF.trans ordθ (at_top _ _) _ cθ _ ic
    exact Subtype.ext ((ee _ iX).trans (fixed _ ic))
  · change M.mem l.val ((V).app e c).val
    rwa [ee _ cm]
  · intro i il
    change M.mem i.val ((V).app G l).val at il
    rw [atl] at il
    exact lower _ il
  · intro i il
    change M.mem i.val ((V).app G l).val at il
    rw [atl] at il
    change M.mem i.val A.val ↔ M.mem i.val ((V).app e A).val
    rw [ee _ am]
    exact agree _ il

end IU13B2.Dyadic.InternalTree.Loom.RankSets
