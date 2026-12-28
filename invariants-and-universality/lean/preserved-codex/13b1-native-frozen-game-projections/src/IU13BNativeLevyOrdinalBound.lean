import RelayLevyAlphabetNative
import IU13B1SmallForcing
import RelayLevyForcingNative
import IU13BGmWords

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B1.Large
open IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension

namespace IU13B1.NativeProjection
theorem small_ordinal_level (M : ZFCModel.{0}) {δ : M.obj} (inf : M.InfiniteCard δ) (zero : M.mem M.empty δ) :
    ∀ n, M.mem n M.omega → ∀ F, (∀ f, M.mem f F ↔ M.Map f n δ) → M.AtMost F δ := by
  refine M.induct (M.env δ) (fun s => ∀ F,
    (∀ f, M.mem f F ↔ M.Map f (s 0) (s 1)) → M.AtMost F (s 1)) (by sets16410) ?_ ?_
  · intro F z
    obtain ⟨r,t⟩ := M.relate F δ (M.env δ) (fun s => s 0 = s 0) (by int16410)
    refine disjoint_codes t (fun _ _ => ⟨_,zero,rfl⟩) ?_
    intro f g _ hf hg _ _ _
    exact map_eq ((z _).mp hf) ((z _).mp hg) (fun _ q => (M.laws.empty_spec _ q).elim)
  · intro n _ ih F z
    change ∀ f, M.mem f F ↔ M.Map f (M.succ n) δ at z
    obtain ⟨B,p⟩ := M.map_space n δ
    obtain ⟨r,t⟩ := M.relate B F (M.env δ) (fun s => M.sub (s 0) (s 1)) (by sets16410)
    change M.Rel B F r M.sub at t
    refine cover_bound (M := M) (r := r) inf (ih B p) ?_ ?_
    · intro f hf
      obtain ⟨g,m,h⟩ := restrict_map ((z _).mp hf)
        (show M.sub n (M.succ n) from fun _ e => (M.mem_succ _ _).mpr (.inl e))
      exact ⟨g,(p _).mpr m,(t.2 _ _ ((p _).mpr m) hf).mpr h⟩
    · intro g hg C q
      obtain ⟨R,l⟩ := M.relate C δ (M.env n)
        (fun s => M.atPair (s 0) (s 2) (s 1)) (by int16410)
      have hn := (M.mem_succ n n).mpr (.inr rfl)
      apply disjoint_codes l
      · intro f hf
        exact ⟨_,(((z _).mp ((q _).mp hf).1).2 n hn).1,(((z _).mp ((q _).mp hf).1).2 n hn).2⟩
      · intro f u y hf hu _ a b
        obtain ⟨h,s⟩ := (q _).mp hf
        obtain ⟨k,d⟩ := (q _).mp hu
        have m := (z _).mp h
        have l := (z _).mp k
        apply map_eq m l
        intro i hi
        rcases (M.mem_succ _ _).mp hi with e|rfl
        · have w := (((p _).mp hg).2 i e).2
          exact (map_at m (((t.2 _ _ hg h).mp s) _ w)).trans
            (map_at l (((t.2 _ _ hg k).mp d) _ w)).symm
        · exact (map_at m a).trans (map_at l b).symm

variable {M : ZFCModel.{0}} {δ κ : M.obj}

theorem levy_carrier_bound (h : Inaccessible M δ) :
    M.AtMost (levyPresentation M δ).carrier δ := by
  let F := (levyPresentation M δ).carrier
  have w (f : M.obj) : M.mem f F ↔ ∃ n, M.mem n M.omega ∧ M.Map f n δ := by
    refine ((levyPresentation M δ).valid f).trans ?_
    exact exists_congr (fun _ => and_congr_right (fun _ => ⟨LevyGraph.map,LevyGraph.of_map⟩))
  obtain ⟨R,l⟩ := M.relate M.omega F (M.env δ)
    (fun s => M.Map (s 1) (s 0) (s 2)) (by sets16410)
  have inf : M.InfiniteCard δ := ⟨h.1,.inr h.2.1⟩
  refine cover_bound (r := R) inf (sub_bound (h.1.1.1 _ h.2.1)) ?_ ?_
  · intro f hf
    obtain ⟨n,hn,q⟩ := (w _).mp hf
    exact ⟨n,hn,(l.2 _ _ hn hf).mpr q⟩
  · intro n hn B k
    apply small_ordinal_level M inf (h.1.1.1 _ h.2.1 _ M.laws.infinity.1.1) n hn
    intro f
    rw [k]
    constructor
    · exact fun ⟨h,t⟩ => (l.2 _ _ hn h).mp t
    · intro t
      have h := (w _).mpr ⟨n,hn,t⟩
      exact ⟨h,(l.2 _ _ hn h).mpr t⟩

/-- The genuine δ-Levy collapse is small in the actual original higher
measurable, which survives and supplies the rank alphabet for new reals. -/
theorem levy_retains_alphabet (hδ : Inaccessible M δ) (dk : M.mem δ κ)
    (hk : IU13B1.Large.Measurable M κ) {G : Set M.obj} (g : Generic (levyOrder M δ) G) :
    let P := levyPresentation M δ
    let E := extension P g
    IU13B1.Large.Measurable E (check P g κ) ∧ E.sub E.omegaOne (check P g κ) := by
  let P := levyPresentation M δ
  let E := extension P g
  have hm : IU13B1.Large.Measurable E (check P g κ) :=
    measurable_upward P g hk ⟨δ,dk,levy_carrier_bound hδ⟩
  rcases E.laws.omegaOne_spec.2.2 _ hm.1 hm.2.1 with eq|lo
  · exact ⟨hm,fun _ h => eq ▸ h⟩
  · exact ⟨hm,hm.1.1.1 _ lo⟩

end IU13B1.NativeProjection
