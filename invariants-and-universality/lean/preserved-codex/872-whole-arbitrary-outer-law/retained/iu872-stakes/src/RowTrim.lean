import RowContains

/-! A bounded support can be trimmed by all omissible rows at once.
The induction predicate queries a single separated powerset table. -/
namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 3000000

namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {I D a q L F H C J K G x y i n : V}
local notation "X" => z.ops.El (z.model.space I D)
local notation "R" => z.ops.El (z.model.space I z.model.tape)

theorem row_trim (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (hf : z.ops.Sub F I) (cf : z.ops.Sub C F)
    (hn : z.ops.E n z.ops.N) (bd : z.ops.Sub F n) (fix : A.Stable G F)
    (dropRow : ∀ i, z.ops.E i F → ¬ z.ops.E i C → ∀ H, (∀ j, z.ops.E j H ↔ z.ops.E j I ∧ ¬ j = i) → A.Stable G H) :
    A.Stable G C := by
  obtain ⟨B,eb⟩ := A.stable_table G
  let P := fun m => ∃ K, z.ops.E K B ∧ ∀ i, z.ops.E i K ↔ z.ops.E i F ∧ (z.ops.E i C ∨ ¬ z.ops.E i m)
  have init : P z.ops.zero := by
    refine ⟨F,(eb _).mpr ⟨hf,fix⟩,fun i => ⟨fun e => ⟨e,.inr fun a => z.model.empty a⟩,And.left⟩⟩
  have step (m) (_ : z.ops.E m z.ops.N) (ih : P m) : P (z.ops.succ m) := by
    obtain ⟨K,hk,ek⟩ := ih
    obtain ⟨sk,st⟩ := (eb _).mp hk
    by_cases e : z.ops.E m F ∧ ¬ z.ops.E m C
    · obtain ⟨H,eh⟩ := z.model.sep I (fun i => ¬ i = m) (by zf_form)
      obtain ⟨W,ew⟩ := z.model.sep K (fun i => z.ops.E i H) (by zf_form)
      have sh : z.ops.Sub H I := fun _ v => ((eh _).mp v).1
      have sw : z.ops.Sub W I := fun _ v => sk _ ((ew _).mp v).1
      refine ⟨W,(eb _).mpr ⟨sw,z.row_meet d A sk sh ew st (dropRow m e.1 e.2 H eh)⟩,?_⟩
      intro i
      rw [ew,eh,ek,z.model.succ]
      by_cases eq : i = m
      · subst i
        simp [e.2]
      · exact ⟨fun a => ⟨a.1.1,a.1.2.imp_right (fun l t => l (t.resolve_right eq))⟩,
          fun a => ⟨⟨a.1,a.2.imp_right (fun l t => l (.inl t))⟩,hf _ a.1,eq⟩⟩
    · refine ⟨K,hk,?_⟩
      intro i
      rw [ek,z.model.succ]
      refine and_congr_right fun fi => ?_
      by_cases nc : z.ops.E i C
      · simp [nc]
      refine or_congr Iff.rfl ?_
      have ne : i ≠ m := fun eq => e ⟨eq ▸ fi,eq ▸ nc⟩
      exact ⟨fun a b => a (b.resolve_right ne),fun a b => a (.inl b)⟩
  obtain ⟨K,hk,ek⟩ := z.model.nat_ind P (by unfold P; zf_form) init step hn
  have eq : K = C := z.model.ext fun i => (ek i).trans
    ⟨fun a => a.2.resolve_right (fun l => l (bd _ a.1)),fun a => ⟨cf _ a,.inl a⟩⟩
  exact eq ▸ ((eb _).mp hk).2

end ZFAD
end IU872.ZF

