import IU13BWStage

/-! For each rank below δ in the extension, find one ground rank
strictly below δ containing names for the entire rank. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}
open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

theorem stage_step (h : Inaccessible M δ) (v : levels M δ V)
    (m : M.Map f A.carrier b) (inj : M.InjOn f A.carrier)
    (d : M.mem b δ) (tf : LabelFilter A g f T) {K a : (extension A g).obj}
    (w : levels (extension A g) (check A g δ) K)
    (ha : (extension A g).mem a (check A g δ))
    (prev : ∀ i, (extension A g).mem i a →
      ∃ z, (extension A g).mem z (check A g δ) ∧ Stage (extension A g) T (check A g V) K i z) :
    ∃ z, (extension A g).mem z (check A g δ) ∧ Stage (extension A g) T (check A g V) K a z := by
  obtain ⟨u,hu,q⟩ := step_bound A g h ⟨b,d,f,m,inj⟩ v w ha prev
  obtain ⟨c,hc,r⟩ := rows_below v ⟨h.1,.inr h.2.1⟩ hu d
  refine ⟨check A g c,(old_iff A g _ _).mpr hc,(stage_iff A g v w ha hc).mpr ?_⟩
  intro y hy
  obtain ⟨i,hi,u'⟩ := (w.2 _ (below_top ha) _).mp hy
  obtain ⟨B,s,a'⟩ := name_value A g m inj tf (M.app V u) (Y := y)
    (fun x hx => q _ hi _ (u' _ hx))
  exact ⟨check A g B,(old_iff A g _ _).mpr (r B s),a'⟩

theorem bounded_names (h : Inaccessible M δ) (v : levels M δ V)
    (m : M.Map f A.carrier b) (inj : M.InjOn f A.carrier)
    (d : M.mem b δ) (tf : LabelFilter A g f T) {K : (extension A g).obj}
    (w : levels (extension A g) (check A g δ) K) :
    ∀ a, (extension A g).mem a (check A g δ) →
      ∃ c, M.mem c δ ∧ Covers (extension A g) T (check A g (M.app V c))
        ((extension A g).app K a) := by
  let E := extension A g
  let p := fun (a : E.obj) =>
    ∃ z, E.mem z (check A g δ) ∧ Stage E T (check A g V) K a z
  have code : E.D (fun s => ¬∃ z, E.mem z (s 1) ∧ Stage E (s 2) (s 3) (s 4) (s 0) z) := by
    apply ZFCModel.D.neg
    apply ZFCModel.D.some
    exact (ZFCModel.D.atom E 0 2).both (dStage E 3 4 5 1 0)
  obtain ⟨D',q⟩ := E.cut (check A g δ)
    (push (check A g δ) (push T (push (check A g V) (E.env K)))) _ code
  change ∀ a, E.mem a D' ↔ E.mem a (check A g δ) ∧ ¬p a at q
  intro a ha
  have ok : p a := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨z,hz,u⟩ := E.laws.foundation D' (nonempty_set ((q a).mpr ⟨ha,bad⟩))
    obtain ⟨za,n⟩ := (q _).mp hz
    apply n
    apply stage_step A g h v m inj d tf w za
    intro i hi
    have lab := trans_image (base A g) h.1.1.1 _ za _ hi
    exact Classical.byContradiction fun neg => u _ hi ((q _).mpr ⟨lab,neg⟩)
  obtain ⟨z,hz,u⟩ := ok
  obtain ⟨c,hc,rfl⟩ := (old_members A g _ _).mp hz
  exact ⟨c,hc,(stage_iff A g v w ha hc).mp u⟩

theorem full_level (h : Inaccessible M δ) (v : levels M δ V)
    (m : M.Map f A.carrier b) (inj : M.InjOn f A.carrier)
    (d : M.mem b δ) (tf : LabelFilter A g f T) {K : (extension A g).obj}
    (w : levels (extension A g) (check A g δ) K) :
    Covers (extension A g) T (check A g (M.app V δ))
      ((extension A g).app K (check A g δ)) := by
  intro y hy
  obtain ⟨a,ha,s⟩ := (w.2 _ (at_top _ _) _).mp hy
  obtain ⟨u,hu,q⟩ := bounded_names A g h v m inj d tf w a ha
  obtain ⟨B,r,p⟩ := name_value A g m inj tf (M.app V u) (Y := y)
    (fun x hx => q _ (s _ hx))
  obtain ⟨c,hc,t⟩ := rows_below v ⟨h.1,.inr h.2.1⟩ hu d
  exact ⟨check A g B,(old_iff A g _ _).mpr (v.mono h.1.1 (at_top _ _) hc _ (t _ r)),p⟩

end IU13B1.SmallNames
