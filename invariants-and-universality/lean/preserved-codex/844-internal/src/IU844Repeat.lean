import IU844BlockCost
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n r h m p : Num A} {b R Y : M}
set_option maxHeartbeats 28000000
set_option maxRecDepth 8400

def Halved (w B r h : M) (Y R : M) : Prop :=
  ∃ i k, i ∈ᵐ w ∧ k ∈ᵐ w ∧ NMul h B i ∧ Plan Y R i k ∧
    ∃ x y u v, x ∈ᵐ w ∧ y ∈ᵐ w ∧ u ∈ᵐ w ∧ v ∈ᵐ w ∧
      NExpTwo h x ∧ NExpTwo i y ∧ NMul x k u ∧ NMul y r v ∧ Sub u v

theorem halved_iff : Halved A.w i.val r.val h.val Y R ↔
    ∃ k : Num A, Plan Y R (h*i).val k.val ∧ pow2 h*k ≤ pow2 (h*i)*r := by
  constructor
  · rintro ⟨l,k,lw,kw,prod,plan,x,y,u,v,xw,yw,uw,vw,hx,ly,xk,yr,le⟩
    rw [Num.mul_eq h i ⟨l,lw⟩ prod]
    refine ⟨⟨k,kw⟩,plan,?_⟩
    rw [Num.pow_eq h ⟨x,xw⟩ hx,Num.pow_eq ⟨l,lw⟩ ⟨y,yw⟩ ly,
      Num.mul_eq ⟨x,xw⟩ ⟨k,kw⟩ ⟨u,uw⟩ xk,Num.mul_eq ⟨y,yw⟩ r ⟨v,vw⟩ yr]
    exact le
  · rintro ⟨k,plan,le⟩
    exact ⟨_,_,(h*i).mem,k.mem,Num.mul h i,plan,_,_,_,_,(pow2 h).mem,(pow2 (h*i)).mem,
      (pow2 h*k).mem,(pow2 (h*i)*r).mem,pow2_exp h,pow2_exp _,Num.mul _ _,Num.mul _ _,le⟩

theorem Size.repeatBlocks (sr : Size R r) (tb : Two b) (ne : InhabitedSet R)
    (no : ¬ MatrixOffer A.w b n.val Y R) (h : Num A) :
    ∃ k : Num A, Plan Y R (h*spanCount n).val k.val ∧ pow2 h*k ≤ pow2 (h*spanCount n)*r := by
  let B := spanCount n
  let P := fun h : Num A => ∃ k : Num A, Plan Y R (h*B).val k.val ∧ pow2 h*k ≤ pow2 (h*B)*r
  let Q := fun h => Halved A.w B.val r.val h Y R
  have dq : PredD (fun a : Fin 1 → M => Q (a 0)) := by
    have h₆ := FO.lift (FO.lift₅ (FO.proj (M := M) (0 : Fin 1)))
    unfold Q Halved Sub
    repeat' first | apply FO.plan | apply FO.mul | apply FO.expTwo | in_step
  refine Num.induction P Q dq (fun x => (halved_iff (h := x) (i := B) (r := r)).symm) ?_ ?_ h
  · unfold P
    rw [zero_mul]
    have mp : Maps A.zero A.zero Y :=
      ⟨⟨fun x e => absurd e (A.ez x),fun x e => absurd e (A.ez x)⟩,
        fun x _ e => absurd e (A.ez x)⟩
    obtain ⟨U,tu,_⟩ := sr.tokens 0 A.zero
    exact ⟨r,⟨A.zero,U,mp,tu,tu.empty sr⟩,le_rfl⟩
  · rintro h ⟨k,p,le⟩
    obtain ⟨m,pm,bd⟩ := Plan.block (i := h*B) (k := k) (n := n) p tb ne no
    unfold P
    rw [add_mul,one_mul]
    refine ⟨m,pm,?_⟩
    rw [pow2_next,add_mul,← mul_add,pow2_add]
    calc
      _ ≤ pow2 h * (pow2 B * k) := mul_le_mul_of_nonneg_left bd (Num.nonneg _)
      _ = pow2 B * (pow2 h * k) := mul_left_comm _ _ _
      _ ≤ pow2 B * (pow2 (h*B) * r) := mul_le_mul_of_nonneg_left le (Num.nonneg _)
      _ = _ := by rw [← mul_assoc,mul_comm (pow2 B)]

end IU844
