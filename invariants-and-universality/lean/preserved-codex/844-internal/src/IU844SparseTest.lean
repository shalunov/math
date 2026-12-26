import IU844Incidence

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c Y q τ A g h coin B : M} {R : M → M → M → Prop}
set_option maxHeartbeats 16800000

theorem not_eventually {v k : M} (zf : ZF M) (hw : Omega w)
    (mv : Maps v w w) (mh : Maps h w w) (no : ¬ EventualLE w v h) (hk : k ∈ᵐ w) :
    ∃ n, n ∈ᵐ w ∧ Sub k n ∧ Over v h n := by
  by_contra bad
  apply no
  refine ⟨k,hk,?_⟩
  intro n x y hn le vx hy
  have xw := mv.2 n x hn vx
  have yw := mh.2 n y hn hy
  apply (zf.natLE hw xw yw).2
  rcases zf.trichotomy hw xw yw with e|e|e
  · exact .inl e
  · exact .inr e
  · exact False.elim (bad ⟨n,hn,le,x,y,vx,hy,e⟩)

end IU844
