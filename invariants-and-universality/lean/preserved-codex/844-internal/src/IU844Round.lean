import IU844Cell
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n l r u v h B d N K D S : Num A}
variable {b R Y U a p s X E T W Z V Q J F g μ y t : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800


theorem Num.cancelPow (p : i * pow2 k = j * pow2 k) : i = j :=
  le_antisymm (le_of_mul_le_mul_right p.le (pow2_pos _))
    (le_of_mul_le_mul_right p.ge (pow2_pos _))

/-- Least saturated subfamily reaching the target. -/
theorem Solid.least (st : Solid W k.val T) (sz : Size T S)
    (ok : d ≤ D*S) : ∃ (U : M) (u : Num A), Sub U T ∧ Solid W k.val U ∧ Size U u ∧
    d ≤ D*u ∧ ∀ (V : M) (v : Num A), Sub V T → Solid W k.val V → Size V v → d ≤ D*v → u ≤ v := by
  let P := fun i => ∃ U c, Sub U T ∧ Solid W k.val U ∧ Equip i U ∧
    c ∈ᵐ A.w ∧ NMul D.val i c ∧ Sub d.val c
  obtain ⟨X,hX⟩ := A.zf.sep P A.w (by
    unfold P Sub
    repeat' first | apply FO.solid | apply FO.equip | apply FO.mul | in_step)
  have hit : ∀ (V : M) (v : Num A), Sub V T → Solid W k.val V → Size V v → d ≤ D*v → v.val ∈ᵐ X :=
    fun V v sub so sv h => (hX _).2 ⟨v.mem,V,_,sub,so,sv,(D*v).mem,Num.mul D v,h⟩
  obtain ⟨i,ix,mi⟩ := A.zf.minimum A.hw (s := X) (fun x h => ((hX x).1 h).1)
    ⟨_,hit T S (Sub.refl _) st sz ok⟩
  obtain ⟨iw,U,c,sub,so,su,cw,m,dc⟩ := (hX i).1 ix
  refine ⟨U,⟨i,iw⟩,sub,so,su,?_,fun V v sv s h le => mi _ (hit V v sv s h le)⟩
  rw [Num.mul_eq D ⟨i,iw⟩ ⟨c,cw⟩ m]
  exact dc

theorem Solid.roundUp (st : Solid W k.val T) (sz : Size T S)
    (tw : Sub T W) (tb : Two b) (fw : FuncSpace N.val b W)
    (kN : k ≤ N) (eq : B * pow2 k = pow2 N)
    (dp : 0 < d) (ok : d ≤ D*S) :
    ∃ (U : M) (u : Num A), Sub U T ∧ Solid W k.val U ∧ Size U u ∧
      d ≤ D*u ∧ D*u ≤ d + D*B := by
  obtain ⟨U,u,sub,so,su,le,mi⟩ := st.least sz ok
  refine ⟨U,u,sub,so,su,le,?_⟩
  have up : 0 < u := by
    by_contra h
    have he := le_antisymm (le_of_not_gt h) (Num.nonneg u)
    rw [he,mul_zero] at le
    exact not_le_of_gt dp le
  obtain ⟨t,tu⟩ := su.nonempty.mp up
  obtain ⟨Z,hZ⟩ := A.zf.cell W t k.val
  obtain ⟨c,sc,cp,ce⟩ := hZ.size kN (tw _ (sub t tu)) tb fw
  obtain rfl := Num.cancelPow (ce.trans eq.symm)
  have zu : Sub Z U := fun x hx => so t x tu ((hZ x).1 hx).1 ((hZ x).1 hx).2
  obtain ⟨V,hV⟩ := A.zf.diff U Z
  obtain ⟨v,sv,e⟩ := su.diff sc zu hV
  have vt : Sub V T := fun x hx => sub _ ((hV x).1 hx).1
  have vs := so.diff hZ.solid (sub.trans tw) hV
  have sm : D*v ≤ d := by
    refine le_of_not_gt (fun q => ?_)
    have uv := mi V v vt vs sv q.le
    rw [e] at uv
    exact not_le_of_gt (lt_add_of_pos_left _ cp) uv
  rw [e,mul_add,add_comm]
  exact add_le_add_left sm _

end IU844
