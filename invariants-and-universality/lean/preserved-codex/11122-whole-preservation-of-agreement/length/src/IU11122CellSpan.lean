import IU11122MaximalSignedCells

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

theorem cell_span (hp : 0 < K) (a : Tick A B D l) (b : Tick (A+K) B D r) :
    ∃ i j, SpanBranch l r i D j D (K*D) ∧ (A+K ≤ B+B → i ≤ B ∧ j ≤ B) := by
  have bound {u v : N V} (e : B+u=v) (h : v≤B+B) : u≤B :=
    (add_le_add_iff_left B).mp (e.le.trans h)
  have neg {u v : N V} (e : v+u=B) : u≤B :=
    (le_add_of_nonneg_left (N.nonneg _)).trans e.le
  rcases a with ⟨i,ei,rfl⟩|⟨i,_,ei,rfl⟩ <;> rcases b with ⟨j,ej,rfl⟩|⟨j,_,ej,rfl⟩
  · have e : i+K=j := add_left_cancel (a := B) (by rw [← add_assoc,ei,ej])
    exact ⟨i,j,.inl ⟨rfl,rfl,by rw [← add_mul,e]⟩,
      fun h => ⟨bound ei ((plus_incr _ hp).le.trans h),bound ej h⟩⟩
  · have le : B ≤ A := (le_add_of_nonneg_right (N.nonneg _)).trans ei.le
    exact ((plus_incr _ hp).not_ge
      ((le_add_of_nonneg_right (N.nonneg _)).trans (ej.le.trans le))).elim
  · have e : K=i+j := add_left_cancel (a := A) (by rw [← add_assoc,ei,ej])
    exact ⟨i,j,.inr (.inr ⟨rfl,rfl,by rw [e,add_mul]⟩),fun h => ⟨neg ei,bound ej h⟩⟩
  have e : j+K=i := add_left_cancel (a := A) (by rw [add_comm j,← add_assoc,ej,ei])
  exact ⟨i,j,.inr (.inl ⟨rfl,rfl,by rw [← add_mul,e]⟩),fun _ => ⟨neg ei,neg ej⟩⟩


theorem span_determines (a : SpanBranch l r A B C D K)
    (b : SpanBranch l r A₀ B₀ C₀ D₀ K₀) : B=B₀ ∧ D=D₀ ∧ K=K₀ := by
  have tag {i j : V.obj} {a b c d : N V}
      (eq : V.ordered i (frac a b) = V.ordered j (frac c d)) :
      i=j ∧ a=c ∧ b=d := by
    obtain ⟨h,e⟩ := ordered_inj (M := V) eq
    obtain ⟨u,v⟩ := ordered_inj (M := V) e
    exact ⟨h,N.ext u,N.ext v⟩
  rcases a with ⟨rfl,rfl,e⟩|⟨rfl,rfl,e⟩|⟨rfl,rfl,e⟩ <;>
    rcases b with ⟨u,v,t⟩|⟨u,v,t⟩|⟨u,v,t⟩ <;>
    obtain ⟨i,rfl,rfl⟩ := tag u <;> obtain ⟨j,rfl,rfl⟩ := tag v
  all_goals first | exact ((tag_neq V) i).elim | exact ((tag_neq V) j).elim | exact ((tag_neq V).symm i).elim | exact ((tag_neq V).symm j).elim | exact ⟨rfl,rfl,add_left_cancel (e.trans t.symm)⟩ | exact ⟨rfl,rfl,e.trans t.symm⟩

theorem tick_open_length (hd : 0 < D) (hp : 0 < K)
    (a : Tick A B D l) (b : Tick (A+K) B D r) (len : OpenLength V (openPair V l r) w) :
    Weight K D w := by
  rcases len with ⟨eq,_⟩|⟨l',r',eq,_,_,_,_,_,_,_,_,side,wt⟩
  · exact ((tag_neq V).symm (ordered_inj (M := V) eq).1).elim
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (ordered_inj (M := V) eq).2
  obtain ⟨i,j,step,_⟩ := cell_span hp a b
  obtain ⟨rfl,rfl,rfl⟩ := span_determines step side
  exact (weight_scale hd hd).mp wt

end
end IU11122
