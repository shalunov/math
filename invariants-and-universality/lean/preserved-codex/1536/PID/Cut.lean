import PID.Program

/-! The small intermediate host at arbitrary bounds. All sorts of the
large model use one module, so one closed submodule suffices for them. -/
namespace PIDVariant
noncomputable section
open scoped Cardinal Classical
universe u
variable {R Y : Type u} [CommRing R] [Countable R] {P : Signature.{u}}
    [Countable P.sorts] [Countable P.Sym] {a b : Cardinal.{u}}

abbrev Queries (P : Signature.{u}) (Y : Type u) := P.sorts → Y → ℕ → Tape Y

theorem cut_host [IsDomain R] [IsPrincipalIdealRing R]
    (hb : ℵ₀ ≤ b) (hy : #Y ≤ b) (B : Script P Y) (m : Markers R P Y) (U : Queries P Y) :
    ∃ H : Tensors R P b, ∀ (A : Tensors R P a) (e : Labels A Y),
      Reads A (plan A) B m e →
      (∀ s x n j k, U s (e s (.inr (.inl x))) n j k =
        e s ((plan A s).message x n j k)) → PureReceives A H := by
  let seed (p : P.sorts × Y) := interpret (m p.1) (U p.1 p.2)
  have hs : #(Set.range seed) ≤ b := Cardinal.mk_range_le.trans
    (binary_pair_bound hb (Cardinal.mk_le_aleph0.trans hb) hy)
  obtain ⟨K,hK,hc,hf⟩ := small_closed_submodule hb P.arity (run B m) (Set.range seed) hs
  let H : Tensors R P b := {
    X := fun _ => K
    size := fun _ => hK
    op := fun f => ((run B m f).compLinearMap (fun _ => K.subtype)).codRestrict K
      (fun x => hf f (fun i => (x i).val) (fun i => (x i).property)) }
  refine ⟨H,fun A e hr hu => ?_⟩
  have hmem (s : P.sorts) (x : A.X s) : (plan A s).embed (e s) x ∈ K := by
    apply hc
    refine ⟨(s,e s (.inr (.inl x))),?_⟩
    have hq : U s (e s (.inr (.inl x))) =
        fun n j k => e s ((plan A s).message x n j k) :=
      funext fun n => funext fun j => funext fun k => hu s x n j k
    change interpret (m s) (U s (e s (.inr (.inl x)))) = _
    rw [hr.1,hq]
    exact (plan A s).interpret_message (e s) x
  exact ⟨fun s => ((plan A s).embed (e s)).codRestrict K (hmem s),
    fun s => ((plan A s).embed_pure (e s)).restrict_codomain K (hmem s),
    fun f x => Subtype.ext (run_reads A (plan A) hr f x)⟩

#print axioms cut_host
end
end PIDVariant
