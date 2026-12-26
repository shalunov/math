import IU844Divide
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n l r u v h B d N K D S : Num A}
variable {b R Y U a p s X E T W Z V Q J F g μ y t : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800


/-- Formula for the excess capacity that must be kept in reserve. -/
def Room (w r D j S B : M) : Prop :=
  ∃ a c x y, a ∈ᵐ w ∧ c ∈ᵐ w ∧ x ∈ᵐ w ∧ y ∈ᵐ w ∧
    NMul r j a ∧ NMul D B c ∧ NAdd a c x ∧ NMul D S y ∧ Sub x y

theorem FO.room (w r D : M) : Internal₃ (Room w r D) := by
  intro α j s b hj hs hb
  unfold Room Sub
  repeat' first | apply FO.mul | apply FO.add | in_step

theorem room_iff (r D j S B : Num A) :
    Room A.w r.val D.val j.val S.val B.val ↔ r*j+D*B ≤ D*S := by
  constructor
  · rintro ⟨a,c,x,y,aw,cw,xw,yw,pa,pc,px,py,sub⟩
    rw [Num.mul_eq r j ⟨a,aw⟩ pa,Num.mul_eq D B ⟨c,cw⟩ pc,
        Num.add_eq ⟨a,aw⟩ ⟨c,cw⟩ ⟨x,xw⟩ px,Num.mul_eq D S ⟨y,yw⟩ py]
    exact sub
  · exact fun h => ⟨_,_,_,_,(r*j).mem,(D*B).mem,(r*j+D*B).mem,(D*S).mem,
      Num.mul r j,Num.mul D B,Num.add _ _,Num.mul D S,h⟩

def Capacity (w r D k J T : M) : Prop :=
  ∃ j S B m, j ∈ᵐ w ∧ S ∈ᵐ w ∧ B ∈ᵐ w ∧ m ∈ᵐ w ∧
    Equip j J ∧ Equip S T ∧ NExpTwo k m ∧ NMul B m r ∧ Room w r D j S B

theorem FO.capacity (w r D : M) : Internal₃ (Capacity w r D) := by
  intro α k j t hk hj ht
  unfold Capacity
  repeat' first | apply FO.equip | apply FO.expTwo | apply FO.mul | apply FO.room | in_step

theorem capacity_iff (N D k : Num A) (J T : M) :
    Capacity A.w (pow2 N).val D.val k.val J T ↔
    ∃ j S : Num A, Size J j ∧ Size T S ∧ Enough N D k j S := by
  constructor
  · rintro ⟨j,s,b,m,jw,sw,bw,mw,ej,es,exp,prod,c⟩
    refine ⟨⟨j,jw⟩,⟨s,sw⟩,ej,es,⟨b,bw⟩,?_,(room_iff (pow2 N) D ⟨j,jw⟩ ⟨s,sw⟩ ⟨b,bw⟩).1 c⟩
    rw [Num.pow_eq k ⟨m,mw⟩ exp]
    exact Num.mul_eq ⟨b,bw⟩ ⟨m,mw⟩ (pow2 N) prod
  · rintro ⟨j,s,ej,es,b,e,c⟩
    refine ⟨_,_,_,_,j.mem,s.mem,b.mem,(pow2 k).mem,ej,es,pow2_exp k,?_,
      (room_iff (pow2 N) D j s b).2 c⟩
    rw [← e]
    exact Num.mul _ _

def Share (w r D X Y : M) : Prop :=
  ∃ u v a c, u ∈ᵐ w ∧ v ∈ᵐ w ∧ a ∈ᵐ w ∧ c ∈ᵐ w ∧
    Equip u X ∧ Equip v Y ∧ NMul r u a ∧ NMul D v c ∧ Sub a c

theorem FO.share (w r D : M) : Internal₂ (Share w r D) := by
  intro α x y hx hy
  unfold Share Sub
  repeat' first | apply FO.equip | apply FO.mul | in_step

theorem share_iff (r D : Num A) (X Y : M) :
    Share A.w r.val D.val X Y ↔ ∃ u v : Num A, Size X u ∧ Size Y v ∧ r*u ≤ D*v := by
  constructor
  · rintro ⟨u,v,a,c,uw,vw,aw,cw,eu,ev,pa,pc,sub⟩
    refine ⟨⟨u,uw⟩,⟨v,vw⟩,eu,ev,?_⟩
    rw [Num.mul_eq r ⟨u,uw⟩ ⟨a,aw⟩ pa,Num.mul_eq D ⟨v,vw⟩ ⟨c,cw⟩ pc]
    exact sub
  · rintro ⟨u,v,eu,ev,sub⟩
    exact ⟨_,_,_,_,u.mem,v.mem,(r*u).mem,(D*v).mem,eu,ev,Num.mul r u,Num.mul D v,sub⟩

end IU844
