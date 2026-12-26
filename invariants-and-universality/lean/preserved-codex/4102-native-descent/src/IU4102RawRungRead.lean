import IU4102PathMaskComparison
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Every quantity here is read from actual frozen coordinate/code
banks and the canonical evaluator's prior history, not a new
slot value chosen to fit a later proof. -/
structure SuccessorRungRead (w C A G K M P D J i j k x R p masks prev g h d : V) : Prop where
  history : past J i R
  plan : val P i p
  payload : val D i masks
  previous : val R j prev
  edgeTag : val G j g
  parentTag : val K j h
  defaultCode : val A j d
  output : AddressSlotOutput w C j M p R masks prev g h d k x

theorem actualSuccessorRungRead (H : ZF V)
    {w a L C W A G K M P D J i j F' k x : V}
    (ia : i ∈ a) (si : succ j i) (eval : RawEvaluation w C a L W A G K M P D J)
    (is : val J i F') (kx : val F' k x) :
    ∃ R p masks prev g h d, SuccessorRungRead w C A G K M P D J i j k x R p masks prev g h d := by
  obtain ⟨R,r,_,step⟩ := eval.2 i F' ia is
  rcases step with ⟨e,_⟩|⟨_,⟨z,_⟩|⟨j',s',st⟩|⟨l,_⟩⟩
  · exact (noSelfMem H a (e ▸ ia)).elim
  · exact (z j (succMem si)).elim
  · have e := succUniq H s' si
    subst j'
    obtain ⟨p,masks,prev,g,h,d,ip,id',jp,jg,jh,jd,ar⟩ := st
    exact ⟨R,p,masks,prev,g,h,d,⟨r,ip,id',jp,jg,jh,jd,((ar.2 k x).mp kx).2⟩⟩
  · exact (l.2 ⟨j,si⟩).elim

/-- Read the physical path slot from the actual original addressed
evaluation before inspecting its mask. The returned prior history
belongs to the same raw diagram as the path output. -/
theorem actualPathSuccessorRungRead (H : ZF V)
    {w a L C W A G K M P D J i R p f n x : V}
    (ha : ord a) (ia : i ∈ a) (lad : ladder w a L)
    (rungs : ∀ r, rel L i n r → ∃ j, succ j r)
    (prior : past J i R) (out : PathOutput w L W R i p f)
    (eval : RawEvaluation w C a L W A G K M P D J) (nx : val f n x) :
    ∃ r j k U bank masks prev g h d, succ j r ∧ PhysicalLocation w L W i p n r k ∧
      SuccessorRungRead w C A G K M P D J r j k x U bank masks prev g h d := by
  obtain ⟨r,k,g',pk,rg,gk⟩ := physicalLocationOfPick ((out.2 n x).mp nx).2
  have temp := pk
  obtain ⟨_,_,nr,_,_,_⟩ := temp
  obtain ⟨j,jr⟩ := rungs r nr
  have ra := ha.1 i ia r (ladderRankBelow lad nr)
  obtain ⟨U,bank,masks,prev,g,h,d,t⟩ := actualSuccessorRungRead H ra jr eval ((valPast prior).mp rg).2 gk
  exact ⟨r,j,k,U,bank,masks,prev,g,h,d,jr,pk,t⟩

end IU4102.Native
