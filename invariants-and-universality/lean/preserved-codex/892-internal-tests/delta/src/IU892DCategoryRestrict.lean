import IU892DCategoryMeet

/-! Restrict the original prefix graph to its preceding coordinates.
Large events and the selection rule depend only on these coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.CategoryPrefix
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q P G R S Q W K g h v C T D' : M}

theorem restrict (Z : ZF M) (hP : Prefix P m c w) (hn : n ∈ₘ w) (hsub : Sub n m) :
    ∃ Q, Prefix Q n c w ∧ Sub Q P ∧ ∀ i q, i ∈ₘ n → (Get P i q ↔ Get Q i q) := by
  obtain ⟨Q,hQ⟩ := Z.cut P (fun e => ∃ i q, i ∈ₘ e (param n) ∧ OP (e arg) i q)
    (by apply D.ex; apply D.ex; apply D.conj; apply D.atom; apply D.OP)
  change ∀ p, p ∈ₘ Q ↔ p ∈ₘ P ∧ ∃ i q, i ∈ₘ n ∧ OP p i q at hQ
  have sub : Sub Q P := fun p hp => ((hQ p).mp hp).1
  have read (i q : M) (hi : i ∈ₘ n) : Get P i q ↔ Get Q i q := by
    refine ⟨?_,BM.sub_read sub⟩
    rintro ⟨p,hp,h⟩
    exact ⟨p,hp,(hQ p).mpr ⟨h,i,q,hi,hp⟩⟩
  refine ⟨Q,⟨hn,⟨fun p hp => ((hQ p).mp hp).2,?_,?_⟩,
    fun i q h => hP.2.2 i q (BM.sub_read sub h)⟩,sub,read⟩
  · intro i hi
    obtain ⟨q,hq⟩ := hP.2.1.2.1 i (hsub _ hi)
    exact ⟨q,(read i q hi).mp hq⟩
  · intro i q q' h h'
    exact hP.2.1.2.2 _ _ _ (BM.sub_read sub h) (BM.sub_read sub h')

theorem large_same (same : ∀ i q, i ∈ₘ n → (Get P i q ↔ Get Q i q))
    (ha : Large P n a c w) : Large Q n a c w := by
  obtain ⟨T,hT,h0,he⟩ := ha
  refine ⟨T,?_,h0,he⟩
  intro i x hi hx
  apply (hT i x hi hx).trans
  constructor
  · rintro ⟨q,b,hq,hb,hs⟩
    exact ⟨q,b,(same i q hi).mp hq,hb,hs⟩
  · rintro ⟨q,b,hq,hb,hs⟩
    exact ⟨q,b,(same i q hi).mpr hq,hb,hs⟩

theorem select_same (same : ∀ i q, i ∈ₘ n → (Get P i q ↔ Get Q i q))
    (ih : SelectAt Q n c w) : SelectAt P n c w := by
  rintro A hA ⟨a,ha,he⟩
  obtain ⟨g,h,hp,b,hb,hb'⟩ := ih A hA ⟨a,large_same same ha,he⟩
  exact ⟨g,h,hp,b,large_same (fun i q hi => (same i q hi).symm) hb,hb'⟩

#check restrict
#check select_same
#print axioms restrict
#print axioms large_same
#print axioms select_same
end IU.SmallTests.CategoryPrefix
