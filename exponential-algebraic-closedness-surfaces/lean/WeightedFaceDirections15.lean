module
public import WeightedSupportingStratum15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def leadingFace (A:I→Vec n→L[ℂ]ℂ) (i j:I) (x:Vec n):Prop :=
  (A i x).im=(A j x).im ∧ ∀s,(A s x).im≤(A i x).im
def goodContacts (S:Set (Vec n)) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ):Set (Vec n):=
  {x|x∈S ∧ ∃i j k l,Dominant S (fun z=>![(A i-A j) z,(B k-B l) z]) ∧ leadingFace A i j x ∧ leadingFace B k l x}

def RowWeights (S:Set (Vec n)) (w:Fin n→ℕ) (a:ℕ) (A:I→Vec n→L[ℂ]ℂ):Prop:=
  ∀x∈S,∀t:ℂ,t≠0→∀i,A i (weightScale w t x)=t^a*A i x

theorem face_dilates {S:Set (Vec n)} {w:Fin n→ℕ} {a:ℕ} {A:I→Vec n→L[ℂ]ℂ} (aw:RowWeights S w a A)
    (x) (xs:x∈S) {i j} (h:leadingFace A i j x) (s:ℝ) (pos:0<s):leadingFace A i j (weightScale w s x):=by
  have sn:(s:ℂ)≠0:=Complex.ofReal_ne_zero.mpr pos.ne'
  have id (o:I):(A o (weightScale w s x)).im=s^a*(A o x).im:=by rw [aw x xs _ sn,←Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact ⟨by rw [id,id,h.1],fun o=>by rw [id,id];exact mul_le_mul_of_nonneg_left (h.2 o) (pow_nonneg pos.le a)⟩

theorem normals_dilate {S:Set (Vec n)} {w:Fin n→ℕ} {a b:ℕ} {A:I→Vec n→L[ℂ]ℂ} {B:J→Vec n→L[ℂ]ℂ}
    (act:∀x∈S,∀t:ℂ,t≠0→weightScale w t x∈S) (aw:RowWeights S w a A) (bw:RowWeights S w b B)
    (i j:I) (k l:J):WeightedPairImage S (A i-A j) (B k-B l) a b:=by
  intro x xs t tn
  refine ⟨weightScale w t x,act x xs t tn,?_,?_⟩
  · change A i _-A j _=t^a*(A i x-A j x);rw [aw x xs t tn,aw x xs t tn,mul_sub]
  · change B k _-B l _=t^b*(B k x-B l x);rw [bw x xs t tn,bw x xs t tn,mul_sub]

theorem good_finite_directions {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3) (w:Fin n→ℕ) (wp:∀i,0<w i)
    (act:∀x∈S,∀t:ℂ,t≠0→weightScale w t x∈S) {a b:ℕ} (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ)
    (aw:RowWeights S w a A) (bw:RowWeights S w b B) (f:Normal14.BP n)
    (van:∀x∈goodContacts S A B,eval x f=0) (non:∃x∈S,eval x f≠0):
    ∃T:Set (Vec n),T.Finite ∧ ∀x∈goodContacts S A B,x≠0→∃z∈T,∃t:ℂ,t≠0 ∧ x=weightScale w t z:=by
  let G:=goodContacts S A B
  have sc (x) (hx:x∈G) (s:ℝ) (sp:0<s):weightScale w (s:ℂ) x∈G:=by
    obtain ⟨xs,i,j,k,l,d,fd,gd⟩:=hx
    exact ⟨act _ xs _ (Complex.ofReal_ne_zero.mpr sp.ne'),i,j,k,l,d,face_dilates aw x xs fd s sp,face_dilates bw x xs gd s sp⟩
  obtain ⟨T,ft,_,all⟩:=real_exception_finite pr up (show G⊆S from fun _ h=>h.1) f van non w wp sc
  exact ⟨T,ft,fun x hx=>all x (StrictInitial.subset_hull _ hx)⟩

theorem kernel_directions {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3) (w:Fin n→ℕ) (wp:∀i,0<w i)
    (act:∀x∈S,∀t:ℂ,t≠0→weightScale w t x∈S) {a:ℕ} (A:I→Vec n→L[ℂ]ℂ)
    (aw:RowWeights S w a A) (i j:I) (non:∃x∈S,(A i-A j) x≠0):
    ∃T:Set (Vec n),T.Finite ∧ ∀x∈S,(A i-A j) x=0→x≠0→∃z∈T,∃t:ℂ,t≠0 ∧ x=weightScale w t z:=by
  let L:=A i-A j;let G:Set (Vec n):={x∈S|L x=0}
  have sc (x) (hx:x∈G) (t:ℂ) (tn:t≠0):weightScale w t x∈G:=by
    refine ⟨act _ hx.1 _ tn,?_⟩;change A i _-A j _=0;rw [aw x hx.1 _ tn,aw x hx.1 _ tn,←mul_sub];exact mul_eq_zero_of_right _ hx.2
  obtain ⟨T,ft,_,all⟩:=finite_weighted_exception pr up (show G⊆S from fun _ h=>h.1) (linearPoly L)
    (fun z hz=>by simpa only [linearPoly_eval] using hz.2) (by simpa only [linearPoly_eval] using non) w wp sc
  exact ⟨T,ft,fun x xs eq=>all x ⟨xs,eq⟩⟩
end EAC.ResultI.Weighted15.Fan
end
