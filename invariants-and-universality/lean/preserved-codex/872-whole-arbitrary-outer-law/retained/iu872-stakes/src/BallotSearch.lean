import BallotBank

/-! Search over the internal pair (answer, suffix length). Every
certificate search is represented by a genuine oracle recursive graph. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}
local notation "D₂" => h.stDouble
local notation "D₄" => h.stFour

variable {o d' : V}

theorem ballot_search (ho : M.E o h.tape) (r : h.BR o) {n : V} (hn : M.E n M.N)
    (fd : M.IsFun d' n M.two) :
    ∃ w : h.BR o, ∀ i b, h.FiniteVote o r.g n d' i b ↔ ∃ m, h.BHit w.g i m b := by
  let a : BN M := ⟨n,hn⟩
  obtain ⟨f,sp⟩ := h.spell_exists (a:=a) o fd
  let w := h.brVote ho f r a
  refine ⟨w,?_⟩
  intro i b
  constructor
  · intro vote
    let u : BN M := ⟨i,vote.1⟩
    let v : BN M := ⟨b,vote.2.1⟩
    obtain ⟨k,yes⟩ := (h.enough_iff ho r u v sp fd).mp vote
    exact ⟨_,(h.bhit_bn w u (h.bp v k) v).mpr ((h.br_vote ho f r a u v k v).mpr ⟨yes,rfl⟩)⟩
  · rintro ⟨m,hit⟩
    obtain ⟨hi,hm⟩ := h.bhit_args hit
    let u : BN M := ⟨i,hi⟩
    let v : BN M := ⟨b,h.bhit_mem (r:=w) hit⟩
    have res := (h.bhit_bn w u ⟨m,hm⟩ v).mp hit
    obtain ⟨t,k,eq⟩ := h.bsplit ⟨m,hm⟩
    rw [eq] at res
    obtain ⟨yes,e⟩ := (h.br_vote ho f r a u t k v).mp res
    exact (h.enough_iff ho r u v sp fd).mpr ⟨k,e ▸ yes⟩

theorem no_ballot_failure : ¬ h.BallotFailure := by
  rintro ⟨v,c,n,d,hv,_,hn,fd,_,r,_,bad⟩
  exact bad (h.ballot_search hv r hn fd)

theorem no_use_closed_failure : ¬ h.UseClosedFailure :=
  fun ex => h.no_ballot_failure (h.ballot_failure ex)

end
end IU872.ZF.Ops.Model

