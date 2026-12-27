import CrossRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

theorem equal_prefix (h : Prefix M p a x) (k : Prefix M p a y) : x = y :=
  M.laws.ext _ _ (fun _ => (h _).trans (k _).symm)

theorem append_value (it : Iteration M P L T D) (ha : M.mem a M.omegaTwo)
    (hp : M.mem p P) (ep : early M p a) (h : M.atPair T p (M.ordered a t)) :
    ∃ q, M.mem q P ∧ early M q (M.succ a) ∧ Prefix M q a p ∧ M.atPair q a t := by
  let q := M.adjoin p (M.ordered a t)
  have eq (x v) : M.atPair q x v ↔ M.atPair p x v ∨ (x = a ∧ v = t) := by
    apply (M.adjoin_iff _ _ _).trans
    exact or_congr Iff.rfl ⟨fun r => ordered_inj (M := M) r,by rintro ⟨rfl,rfl⟩; rfl⟩
  obtain ⟨⟨pairs,fn,B,b,c,d⟩,pass⟩ := (it.conditions _).mp hp
  obtain ⟨S,m,w⟩ := count_union c (single_count M a)
  have pr : Prefix M q a p := by
    intro z
    constructor
    · intro hz
      obtain ⟨x,v,rfl⟩ := pairs _ hz
      exact ⟨(eq _ _).mpr (.inl hz),_,_,rfl,ep _ ⟨_,hz⟩⟩
    · rintro ⟨k,x,v,rfl,l⟩
      exact ((eq _ _).mp k).resolve_right fun e => not_self M a (e.1 ▸ l)
  have cs : graphCS M q := by
    refine ⟨?_,?_,S,?_,m,?_⟩
    · intro z hz
      exact ((M.adjoin_iff _ _ _).mp hz).elim (pairs _) (fun r => ⟨_,_,r⟩)
    · intro x i j hi hj
      rcases (eq _ _).mp hi with k|⟨d₁,d₂⟩ <;>
        rcases (eq _ _).mp hj with l|⟨e₁,e₂⟩
      · exact fn _ _ _ k l
      · exact (not_self M _ (e₁ ▸ ep _ ⟨_,k⟩ : M.mem a a)).elim
      · exact (not_self M _ (d₁ ▸ ep _ ⟨_,l⟩ : M.mem a a)).elim
      · exact d₂.trans e₂.symm
    · intro z hz
      rcases (w _).mp hz with v|v
      · exact b _ v
      exact (((M.laws.pair_spec _ _ _).mp v).elim id id).symm ▸ ha
    · rintro x ⟨v,k⟩
      apply (w _).mpr
      exact ((eq _ _).mp k).imp (fun r => d _ ⟨_,r⟩)
        (fun r => (M.laws.pair_spec _ _ _).mpr (.inl r.1))
  refine ⟨q,(it.conditions _).mpr ⟨cs,?_⟩,?_,pr,(eq _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  · intro x v k
    rcases (eq _ _).mp k with r|⟨rfl,rfl⟩
    · obtain ⟨l,z,u,j,g⟩ := pass _ _ r
      exact ⟨_,_,(shorten pr ((ord_mem M.laws.omegaTwo_spec.1.1 ha).1 _ (ep _ ⟨_,r⟩))).mp u,j,g⟩
    exact ⟨_,_,pr,rfl,h⟩
  · rintro x ⟨v,k⟩
    exact (M.mem_succ _ _).mpr (((eq _ _).mp k).imp (fun r => ep _ ⟨_,r⟩) And.left)

end IU13B2.Dyadic.Cross
