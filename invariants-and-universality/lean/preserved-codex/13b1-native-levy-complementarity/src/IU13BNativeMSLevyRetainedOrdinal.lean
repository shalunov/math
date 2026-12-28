import IU13BNativeMSCardinalStock
import IU13BNativeMSRankBound
import IU13B1MeasureRows
import IU13BNativeHartogs

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU13B1.NativeProjection IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

/-- No actual injection of a check `θ` into a check `κ` can be added by
a presentation of size at most the old infinite cardinal `κ` if no
such map exists in the original model. Read the true inverse graph
on the generic condition rows; uniqueness is used only on one
individual row and all data defining the old choice relation are
ground-model data. -/
theorem native_small_presentation_retains_noninjection
    {P : Order M.toSets} (A : Presentation P) {G : Set M.obj} (g : Generic P G)
    {θ κ : M.obj} (inf : M.InfiniteCard κ) (small : M.AtMost A.carrier κ)
    (large : ¬ M.AtMost θ κ) :
    ¬ (extension A g).AtMost (check A g θ) (check A g κ) := by
  let E := extension A g
  let e : Inclusion M E := ⟨check A g,fun _ _ p => check_injective A g p,old_members A g⟩
  rintro ⟨f,fm,fi⟩
  obtain ⟨rev,rr⟩ := E.relate (e.j κ) (e.j θ) (E.env f)
    (fun s => E.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change E.Rel (e.j κ) (e.j θ) rev (fun y x => E.atPair f x y) at rr
  obtain ⟨I,i,D,d⟩ := IU13B1.MeasureRows.rows A g rev κ θ
  obtain ⟨R,r⟩ := M.relate θ I (push D (M.env θ))
    (fun s => M.atPair (s 2) (s 1) (s 0) ∧
      ∀ z, M.mem z (s 3) → M.atPair (s 2) (s 1) z → z = s 0) (by sets16410)
  change M.Rel θ I R (fun x u => M.atPair D u x ∧
    ∀ z, M.mem z θ → M.atPair D u z → z = x) at r
  have bθ : M.AtMost θ I := by
    refine disjoint_codes r ?_ ?_
    · intro x xθ
      have hx := (e.mem _ _).mpr xθ
      obtain ⟨y,yκ,ey⟩ := (e.members _ _).mp (fm.2 _ hx).1
      have ey' : E.mem (e.j y) (e.j κ) := (e.mem _ _).mpr yκ
      have fxy : E.atPair f (e.j x) (e.j y) := ey ▸ (fm.2 _ hx).2
      obtain ⟨p,pg,px⟩ := (d y yκ x xθ).mp ((rr.2 _ _ ey' hx).mpr fxy)
      refine ⟨M.ordered y p,(product_entry i y p).mpr ⟨yκ,(A.valid p).mpr (g.valid p pg)⟩,px,?_⟩
      intro z zθ pz
      have hz := (e.mem _ _).mpr zθ
      have fzy := (rr.2 _ _ ey' hz).mp ((d y yκ z zθ).mpr ⟨p,pg,pz⟩)
      exact e.inj _ _ (fi _ _ hz hx ((map_at fm fzy).trans (map_at fm fxy).symm))
    · intro x z u _ zθ _ rx rz
      exact (rx.2 z zθ rz.1).symm
  obtain ⟨K,k⟩ := M.cartesian κ κ
  exact large (IU16410.ZFCModel.trans bθ
    (IU16410.ZFCModel.trans (product_bound i k (M.refl_bound κ) small) (square inf k)))

/-- One fixed old ordinal remains too large through the actual
original collapse. The choice of the ordinal precedes the generic. -/
theorem native_levy_retained_rank_ordinal {δ κ : M.obj}
    (hδ : Inaccessible M δ) (dκ : M.mem δ κ) (hκ : Measurable M κ) :
    ∃ θ, M.Ordinal θ ∧ (¬ M.AtMost θ κ) ∧
      ∀ {G : Set M.obj} (g : Generic (levyOrder M δ) G),
        let A := levyPresentation M δ
        let E := extension A g
        E.Ordinal (check A g θ) ∧ ¬ E.AtMost (check A g θ) (check A g κ) := by
  obtain ⟨θ,oθ,large⟩ := IU13B1.Native.ordinal_not_injects M κ
  have nq : ¬ M.AtMost θ κ := by
    rintro ⟨f,m,i⟩
    exact large f m i
  have inf : M.InfiniteCard κ := ⟨hκ.1,.inr hκ.2.1⟩
  have small : M.AtMost (levyPresentation M δ).carrier κ :=
    IU16410.ZFCModel.trans (levy_carrier_bound hδ) (sub_bound (hκ.1.1.1 _ dκ))
  refine ⟨θ,oθ,nq,?_⟩
  intro G g
  let A := levyPresentation M δ
  let E := extension A g
  let e : Inclusion M E := ⟨check A g,fun _ _ p => check_injective A g p,old_members A g⟩
  exact ⟨ord_image e oθ,native_small_presentation_retains_noninjection A g inf small nq⟩

/-- Uniform old ordinal for all receiver-side well-founded relations
whose actual carrier has size at most the retained measurable. -/
theorem native_uniform_levy_fixed_rank {δ κ : M.obj}
    (hδ : Inaccessible M δ) (dκ : M.mem δ κ) (hκ : Measurable M κ) :
    ∃ θ, M.Ordinal θ ∧ (¬ M.AtMost θ κ) ∧
      ∀ {G : Set M.obj} (g : Generic (levyOrder M δ) G),
        let A := levyPresentation M δ
        let E := extension A g
        E.Ordinal (check A g θ) ∧
        (∀ B R : E.obj, E.AtMost B (check A g κ) →
          InternallyWellFounded E B R →
          ∃ r, E.Map r B (check A g θ) ∧
            ∀ x y, E.mem x B → E.mem y B → E.atPair R y x →
              E.mem (E.app r y) (E.app r x)) := by
  obtain ⟨θ,oθ,big,all⟩ := native_levy_retained_rank_ordinal hδ dκ hκ
  refine ⟨θ,oθ,big,?_⟩
  intro G g
  obtain ⟨o,large⟩ := all g
  refine ⟨o,fun B R size wf => ?_⟩
  exact internal_wf_rank_below_uniform_bound (B := B) (R := R) o
    (fun na => large (IU16410.ZFCModel.trans na size)) wf

end IU13B1.Large
