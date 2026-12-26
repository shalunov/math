import IU844Children
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n l r u v h B d N K D S : Num A}
variable {b R Y U a p s X E T W Z V Q J F g μ y t : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800


theorem paid_constant (gp : ∀ x, x ∈ᵐ J → ∃ y, App p x y)
    (same : ∀ x y, x ∈ᵐ J → App p x y → y = s) (a : M) :
    (s ∈ᵐ a → Losses J p a A.zero) ∧ (¬ s ∈ᵐ a → Losses J p a J) := by
  constructor
  · intro sa x
    refine ⟨fun h => absurd h (A.ez x),?_⟩
    rintro ⟨xj,y,xy,na⟩
    exact False.elim (na ((same x y xj xy).symm ▸ sa))
  · intro ns x
    refine ⟨fun xj => ?_,And.left⟩
    obtain ⟨y,xy⟩ := gp x xj
    exact ⟨xj,y,xy,(same x y xj xy).symm ▸ ns⟩

theorem Output.terminal (mp : Maps p K.val Y) (fy : FuncSpace l.val b Y)
    (js : Sub J K.val) (ms : Maps s l.val b)
    (ma : Matching p l.val s J) (sj : Size J j) (st : Size T S)
    (ok : Enough N D (rad l) j S) (R μ : M) :
    Output A.w (pow2 N).val D.val R p μ l.val Y l.val s J T := by
  obtain ⟨g,gg,rep⟩ := A.zf.constant T s
  have eq : ∀ x y, App g x y → y = s := fun x y h => ((rep x y).1 h).2
  have sm : ∀ x y, x ∈ᵐ J → App p x y → y = s := by
    intro x y xj xy
    exact A.zf.graph_ext ((fy _).1 (mp.2 x y (js x xj) xy)).1 ms.1 (ma x y xj xy).symm
  refine ⟨g,⟨gg,fun x y _ h => (eq x y h).symm ▸ (fy s).2 ms⟩,?_,?_,?_⟩
  · intro x y h
    rw [eq x y h]
    exact PrefixEq.refl _ _
  · intro a m x y z h _ _ xz yh _ c
    rw [eq x z xz,eq y h yh]
  · intro a ar
    have hx := paid_constant (A := A) (fun x h => mp.1.total (js x h)) sm a
    have hz := paid_constant (A := A) (fun _ h => gg.total h) (fun x y _ => eq x y) a
    by_cases sa : s ∈ᵐ a
    · refine ⟨_,_,hx.1 sa,hz.1 sa,(share_iff (pow2 N) D A.zero A.zero).2
        ⟨0,0,Size.empty A.ez,Size.empty A.ez,?_⟩⟩
      rw [mul_zero,mul_zero]
    · exact ⟨_,_,hx.2 sa,hz.2 sa,(share_iff (pow2 N) D J T).2 ⟨j,S,sj,st,ok.basic⟩⟩

end IU844
