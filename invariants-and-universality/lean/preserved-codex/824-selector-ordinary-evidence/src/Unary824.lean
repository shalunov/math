import Prefix824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.UnionCode
open Indexed
universe u
variable {M : Sets.{u}} (h : ZF M)

theorem ranked {p : M.obj} (b : Borel h p) :
    ∃ E G, (∀ i j, Arc M E i j ↔ deps (decode h p) i j) ∧
      Rank.ranking M M.omega E G := by
  obtain ⟨_,_,a,d,_⟩ := stored_decode h b.1.1
  obtain ⟨E,e⟩ := Indexed.union h a d
  have w := (wf_iff E).mp (b.1.2.1.congr fun i j => (e i j).symm)
  obtain ⟨G,g⟩ := Rank.ordinal_rank h w
  exact ⟨E,G,e,g⟩

def diagonal (L : Lists M) : Lists M :=
  ⟨fun i j => L.X i j ∨ L.Y i j,fun _ _ => False,L.pos,L.neg,L.out⟩

theorem diagonal_plain {L : Lists M} (b : plain L) : plain (diagonal L) := by
  intro i
  rcases b i with a|⟨k,a⟩|⟨k,a⟩|⟨k,a⟩
  · exact .inl fun j => ⟨fun p => p.elim (a j).1 (a j).2.1,id,(a j).2.2⟩
  · exact .inr (.inl ⟨k,fun j => ⟨fun p => p.elim (a j).1 (a j).2.1,id,(a j).2.2⟩⟩)
  · exact .inr (.inr (.inl ⟨k,fun j =>
      ⟨⟨fun p => (a j).1.mp (p.resolve_right (a j).2.1),fun e =>
        .inl ((a j).1.mpr e)⟩,id,(a j).2.2⟩⟩))
  · exact .inr (.inr (.inl ⟨k,fun j =>
      ⟨⟨fun p => (a j).2.1.mp (p.resolve_left (a j).1),fun e =>
        .inr ((a j).2.1.mpr e)⟩,id,(a j).2.2⟩⟩))

theorem diagonal_accepts (L : Lists M) (x y : M.obj) (k : O M) :
    accepts (diagonal L) x y k ↔ accepts L x x k := by
  unfold accepts
  apply exists_congr
  intro V
  exact and_congr (and_congr Iff.rfl (forall_congr' fun i => iff_congr Iff.rfl (by
    simp only [diagonal,clause]
    grind))) Iff.rfl

def unary (p : M.obj) := Borel h p ∧ ∀ i j, ¬(decode h p).Y i j
theorem one_input {p : M.obj} (hp : code M p) :
    ∃ q, unary h q ∧ ∀ x, real M x → ∀ y, ∀ i : O M,
      (accepts (decode h q) x y i ↔ eval M p x x i.val) := by
  obtain ⟨a,b,eq⟩ := to_plain h hp
  obtain ⟨sx,sy,sp,sn,so⟩ := stored_decode h b.1.1
  have nil : RelIn M (fun _ _ => False) :=
    ⟨M.empty,fun x y => ⟨fun e => h.empty_spec _ e,False.elim⟩⟩
  have m : stored (diagonal (decode h a)) := ⟨Indexed.union h sx sy,nil,sp,sn,so⟩
  obtain ⟨q,rq,e⟩ := encode h m
  refine ⟨q,?_,?_⟩
  · unfold unary Borel ordinary
    rw [e]
    exact ⟨⟨⟨rq,b.1.2⟩,diagonal_plain b.2⟩,fun _ _ => id⟩
  · rw [e]
    intro x rx y i
    exact (diagonal_accepts _ x y i).trans (eq _ _ rx rx i)
end Brief824.UnionCode
