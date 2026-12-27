import Levels824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {X p s k a b x y : M.obj}
include h
theorem tag_eq (i j : Nat) : number M i = number M j ↔ i = j :=
  ⟨number_inj h,congrArg _⟩

theorem true_atom (es : env M X s) (d : atom M k)
    (u : nat M a) (v : nat M b) (x' : M.atPair s a x) (y' : M.atPair s b y) :
    trueAt M X p (node M k a b) s ↔
      (k = number M 0 ∧ M.mem x y) ∨ (k = number M 1 ∧ x = y) ∨
      (k = number M 2 ∧ M.mem x p) := by
  obtain ⟨C,g,e⟩ := atomic h d u v
  obtain ⟨T,t⟩ := truth_exists h g X p
  rw [truth_iff h g e t es,t _ e _ es,node_test h]
  have q : k ≠ number M 3 ∧ k ≠ number M 4 := by
    rcases d with rfl|rfl|rfl <;> simp [tag_eq h]
  simp only [rule,q.1,q.2,false_and,or_self,or_false]
  obtain ⟨_,_,m⟩ := es
  constructor
  · rintro ⟨l,r,z,w,b⟩
    rw [(h.fmap m z).2.symm.trans (h.fmap m x').2,
      (h.fmap m w).2.symm.trans (h.fmap m y').2] at b
    exact b
  · exact fun b => ⟨_,_,x',y',b⟩

theorem false_literal (p s a b : M.obj) (i : Nat) (u : 2 < i) :
    ¬literal M p s (number M i) a b := by
  rintro ⟨_,_,_,_,(⟨v,_⟩|⟨v,_⟩|⟨v,_⟩)⟩ <;> have := number_inj h v <;> omega

theorem true_imp (es : env M X s) (u : expression M a) (v : expression M b) :
    trueAt M X p (node M (number M 3) a b) s ↔
      (trueAt M X p a s → trueAt M X p b s) := by
  obtain ⟨C,g,e⟩ := imply h u v
  obtain ⟨T,t⟩ := truth_exists h g X p
  obtain ⟨n,nn,z⟩ := sons h g e
  simp [legal,atom,tag_eq h] at z
  have up : ∀ c, below M C n c → below M C M.omega c :=
    fun _ ⟨_,y,b⟩ => ⟨_,h.lt_nat nn y,b⟩
  rw [truth_iff h g e t es,t _ e _ es,node_test h,
    truth_iff h g (up _ z.1) t es,truth_iff h g (up _ z.2) t es]
  simp only [rule,false_literal h _ _ _ _ 3 (by decide),tag_eq h]
  simp

theorem true_all (es : env M X s) (u : expression M a) :
    trueAt M X p (node M (number M 4) a a) s ↔
      ∀ x, M.mem x X → ∀ t, cons M X s x t → trueAt M X p a t := by
  obtain ⟨C,g,e⟩ := quantify h u
  obtain ⟨T,t⟩ := truth_exists h g X p
  obtain ⟨n,nn,z⟩ := sons h g e
  simp [legal,atom,tag_eq h] at z
  obtain ⟨i,ni,r⟩ := z
  have b : below M C M.omega a := ⟨_,h.lt_nat nn ni,r⟩
  rw [truth_iff h g e t es,t _ e _ es,node_test h]
  simp [rule,false_literal h _ _ _ _ 4 (by decide),tag_eq h]
  exact forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun _ =>
    imp_congr_right fun v => (truth_iff h g b t v.1).symm
end Brief824.Relative
