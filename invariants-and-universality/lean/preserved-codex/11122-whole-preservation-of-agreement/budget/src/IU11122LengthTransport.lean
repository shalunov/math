import IU11122SignedLengthEquivalence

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

variable {ord : Forcing.Order V.toSets} (P : Presentation ord) {G₀ : Set V.obj}
    (gen : Generic ord G₀)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem carry_weight (hb : 0 < B) (wt : Weight A B w) :
    Weight (carry P gen A) (carry P gen B) (ι w) := by
  intro r
  have cmp (q : V.obj) (pq : PosRat V.toSets q) :
      RatLT (𝓔).toSets (ι q) (frac (carry P gen A) (carry P gen B)) ↔
      RatLT V.toSets q (frac A B) := by
    obtain ⟨a,b,_,p,rfl⟩ := read_pos pq
    rw [← carry_frac]
    exact carry_rat_lt P gen p hb
  constructor
  · intro hit
    obtain ⟨q,mq,rfl⟩ := (old_members P gen w _).mp hit
    obtain ⟨pq,lt⟩ := (wt _).mp mq
    exact ⟨carry_positive P gen pq,(cmp _ pq).mpr lt⟩
  rintro ⟨pr,lt⟩
  obtain ⟨q,pq,rfl⟩ := positive_from_ground P gen pr
  exact (old_iff P gen _ _).mpr ((wt _).mpr ⟨pq,(cmp _ pq).mp lt⟩)

theorem carry_span (side : SpanBranch l r A B C D K) :
    SpanBranch (ι l) (ι r) (carry P gen A) (carry P gen B) (carry P gen C)
      (carry P gen D) (carry P gen K) := by
  rcases side with ⟨rfl,rfl,e⟩|⟨rfl,rfl,e⟩|⟨rfl,rfl,e⟩
  · exact .inl ⟨check_plus P gen _ _,check_plus P gen _ _,by
      rw [← carry_mul,← carry_mul,← carry_add,e]⟩
  · exact .inr (.inl ⟨check_minus P gen _ _,check_minus P gen _ _,by
      rw [← carry_mul,← carry_mul,← carry_add,e]⟩)
  exact .inr (.inr ⟨check_minus P gen _ _,check_plus P gen _ _,by
    rw [← carry_mul,← carry_mul,← carry_add,e]⟩)

theorem check_length_value {J' h' : (𝓔).obj}
    (cat' : OpenCatalog 𝓔 J') (len' : LengthGraph 𝓔 J' h')
    (le : OpenLength V i w) : (𝓔).app h' (ι i) = ι w := by
  rcases le with ⟨rfl,rfl⟩|⟨l,r,rfl,lt,a,b,c,d,k,hb,hd,side,wt⟩
  · rw [check_open_pad,pad_zero len' cat']
    rfl
  obtain ⟨sl,sr,_⟩ := lessQ_iff.mp lt
  have lt' := (lessQ_check_iff P gen sl sr).mpr lt
  rw [check_open_pair]
  rcases len'.2 _ (pair_mem_open cat' lt') with ⟨eq,_⟩|⟨u,v,eq,_,_,_,_,_,_,_,_,side',wt'⟩
  · exact ((tag_neq 𝓔).symm (ordered_inj (M:=𝓔) eq).1).elim
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=𝓔) (ordered_inj (M:=𝓔) eq).2
  obtain ⟨rfl,rfl,rfl⟩ := span_determines (carry_span P gen side) side'
  have w' := carry_weight P gen (times_pos hb hd) wt
  rw [carry_mul] at w'
  exact weight_unique wt' w'

theorem carry_split (a : SplitSum V x y z) : SplitSum 𝓔 (ι x) (ι y) (ι z) := by
  obtain ⟨i,j,b,hb,u,v,w⟩ := a
  have wt := carry_weight P gen hb w
  rw [carry_add] at wt
  exact ⟨_,_,_,carry_pos P gen hb,carry_weight P gen hb u,carry_weight P gen hb v,wt⟩

end
end IU11122
