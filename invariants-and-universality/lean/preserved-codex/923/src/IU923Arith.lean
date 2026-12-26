import IU923Graph

/-! Images of arithmetic conditions under arithmetic real-valued maps. -/

namespace IU923

open InvariantsUniversality.JPCube
open InvariantsUniversality.JPCube.Effective

/-- Test the arithmetic matrix and the graph on one real witness.
For each input position n, the extra natural witness m is the value y n. -/
theorem proj_of_ar {p : RealVar → Prop} {f : RealVar → B}
    (hp : Ar (fun r (_ : ℕ) => p r)) (hf : Fn f) :
    proj id (fun y => ∃ r, p r ∧ f r = y) := by
  obtain ⟨P, hP, eP⟩ := MatrixCode.of_ar hp
  obtain ⟨G, hG, eG⟩ := MatrixCode.of_ar hf.graph
  let c := fun z : B × B => pairB z.1 z.2
  let d := natTag (natTag c)
  have hmat : proj c (fun z => p (bits z.1)) := by
    have h : proj c (fun z => P (z.1, 0)) :=
      (hP.1.comp (fun z : B × B => (z.1, 0))).recode (.pair .fst .zero)
        (by intros; simp [natTag, c, pairB])
    exact h.congr (fun z => eP z.1 0)
  have hgraph : proj d (fun z => f (bits z.1.1.1) z.1.2 = z.2) := by
    have h : proj d (fun z => G (z.1.1.1, Nat.pair z.1.2 z.2)) :=
      (hG.1.comp (fun z : ((B × B) × ℕ) × ℕ => (z.1.1.1, Nat.pair z.1.2 z.2))).recode
        (.pair (.comp .fst (.comp .fst .fst)) (.pair (.comp .snd .fst) .snd))
        (by intros; simp [natTag, d, c, pairB])
    exact h.congr (fun z => eG z.1.1.1 (z.1.2, z.2))
  have hread : proj d (fun z => z.1.1.2 z.1.2 = z.2) := by
    refine (proj.readAt d (.comp .snd .fst)
      (.eqTest (.comp .snd (.comp .fst (.comp .fst .snd))) (.comp .snd .fst))).congr ?_
    intro z
    simp [d, natTag, c, pairB]
  have hval : proj (natTag c) (fun z => f (bits z.1.1) z.2 = z.1.2 z.2) :=
    (hread.and hgraph).exists_nat.congr (by intro z; simp)
  have heq : proj c (fun z => f (bits z.1) = z.2) :=
    hval.forall_nat.congr (fun _ => funext_iff.symm)
  refine (hmat.and heq).exists_real (c := id) |>.congr (fun y => ?_)
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨bits b, hb⟩
  · rintro ⟨r, hr⟩
    obtain ⟨b, rfl⟩ := bits_surjective r
    exact ⟨b, hr⟩

/-- Read one of countably many Baire reals from the common real variable. -/
noncomputable def tape (k : ℕ) (r : RealVar) (i : ℕ) : ℕ :=
  Effective.least (fun m => r (Encodable.encode (k, i, m)))

theorem tape_fn (k : ℕ) : Fn (tape k) := by
  apply Fn.least (p := fun r i m => r (Encodable.encode (k, i, m)))
  exact Ar.read (Computable.encode.comp ((Computable.const k).pair Computable.id))

theorem tape_surj (v : ℕ → B) : ∃ r : RealVar, ∀ k, tape k r = v k := by
  let P := fun z : ℕ × ℕ × ℕ => z.2.2 = v z.1 z.2.1
  refine ⟨pack P, fun k => ?_⟩
  funext i
  have h (m : ℕ) : pack P (Encodable.encode (k, i, m)) ↔ m = v k i :=
    pack_apply P (k, i, m)
  exact (h _).mp (least_spec (p := fun m => pack P (Encodable.encode (k, i, m)))
    ⟨v k i, (h _).mpr rfl⟩)

end IU923
