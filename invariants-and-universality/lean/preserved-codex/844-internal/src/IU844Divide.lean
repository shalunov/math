import IU844Radius
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n l r u v h B d N K D S : Num A}
variable {b R Y U a p s X E T W Z V Q J F g μ y t : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800


theorem allot (ok : r*(i+j)+D*(B+B+(B+B)) ≤ D*S) :
    r*i+D*B ≤ D*S ∧
    ∀ u v, S = u+v → D*u ≤ r*i+D*B + D*B → r*j+D*B ≤ D*v := by
  have h : r*i+D*B + D*B + (r*j+D*B) ≤ D*S := by
    refine le_trans ?_ ok
    rw [mul_add,mul_add D,mul_add]
    refine le_trans (Num.self_le _ (D*B)) ?_
    exact le_of_eq (by ac_rfl)
  refine ⟨le_trans ((Num.self_le _ _).trans (Num.self_le _ _)) h,?_⟩
  intro u v e bound
  rw [e,mul_add] at h
  exact le_of_add_le_add_left (le_trans (add_le_add_left bound _) h)

def Enough (N D k j S : Num A) : Prop :=
  ∃ B : Num A, B*pow2 k = pow2 N ∧ pow2 N*j + D*B ≤ D*S

theorem Enough.basic (e : Enough N D k j S) : pow2 N*j ≤ D*S := by
  obtain ⟨_,_,h⟩ := e
  exact (Num.self_le _ _).trans h

theorem Enough.divide (e : Enough N D (rad n) (i+j) S) (dp : 0 < D)
    (st : Solid W (rad n).val T) (sz : Size T S)
    (tw : Sub T W) (tb : Two b) (fw : FuncSpace N.val b W)
    (kn : rad (n+1) ≤ N) :
    ∃ U V, ∃ u v : Num A, Sub U T ∧ Sub V T ∧ Diff T U V ∧
      Solid W (rad (n+1)).val U ∧ Solid W (rad (n+1)).val V ∧
      Size U u ∧ Size V v ∧ Enough N D (rad (n+1)) i u ∧ Enough N D (rad (n+1)) j v := by
  obtain ⟨t,ht⟩ := (Size.words N tb fw).nonempty.1 (pow2_pos N)
  obtain ⟨Z,hZ⟩ := A.zf.cell W t (rad (n+1)).val
  obtain ⟨B,_,bp,eq⟩ := hZ.size kn ht tb fw
  obtain ⟨c,ce,h⟩ := e
  rw [rad_four ce eq] at h
  obtain ⟨lo,hi⟩ := allot h
  have sq : Solid W (rad (n+1)).val T := fun x y xt yw p =>
    st x y xt yw (p.shorten (rad_mono (Num.succ_lt n).le))
  obtain ⟨U,u,sub,so,su,le,bound⟩ := sq.roundUp sz tw tb fw kn eq
    (lt_of_le_of_lt (Num.nonneg _) (lt_add_of_pos_right _ (mul_pos dp bp))) lo
  obtain ⟨V,hV⟩ := A.zf.diff T U
  obtain ⟨v,sv,se⟩ := sz.diff su sub hV
  exact ⟨U,V,u,v,sub,(fun x hx => ((hV x).1 hx).1),hV,so,sq.diff so tw hV,su,sv,
    ⟨B,eq,le⟩,⟨B,eq,hi _ _ se bound⟩⟩

end IU844
