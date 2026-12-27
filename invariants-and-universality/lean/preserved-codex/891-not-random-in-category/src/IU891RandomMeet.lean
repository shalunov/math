import IU891RandomChoice
import IU892OrderedMeets

/-! The same null event works for every test on one large set of
histories. Each history section is cut down to the fixed domain H,
so graph uniqueness does not depend on values off that domain. -/
open IU.SmallTests IU.SmallTests.DMeasure IU.SmallTests.Paste
noncomputable section
namespace IU891.Timed.RandomBank
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600
variable {X : Type u} [L.Structure X] {α : Type v}
variable {w c J W f B b a t H F P n i μ x y A Y d e G : X}

theorem good_graph (Z : ZF X) (hF : Graph F w) (H e c : X) :
    ∃ B, Graph B w ∧ ∀ i t a, Get F i t → Get B i a → GoodRows H t e c w a := by
  obtain ⟨s,hs⟩ := Z.power H
  obtain ⟨B,hB,read⟩ := Z.makeMap w s (fun v => ∃ t, Get (v (par F)) (v fstV) t ∧
    GoodRows (v (par H)) t (v (par e)) (v (par c)) (v (par w)) (v sndV))
    (by apply D.ex; apply D.conj; apply D.Get; apply rowsD) (by
      intro i hi
      obtain ⟨t,g⟩ := hF.2.1 i hi
      obtain ⟨a,r⟩ := rows_exist Z H t e c w
      refine ⟨a,⟨(hs a).mpr (fun x m => ((r x).mp m).1),t,g,r⟩,?_⟩
      rintro b ⟨_,u,gu,rb⟩
      have eq := hF.2.2 i u t gu g
      subst u
      exact Z.ext fun x => (rb x).trans (r x).symm)
  change ∀ i a, Get B i a → ∃ t, Get F i t ∧ GoodRows H t e c w a at read
  refine ⟨B,hB.1,?_⟩
  intro i t a g h
  obtain ⟨u,gu,r⟩ := read i a h
  exact hF.2.2 i u t gu g ▸ r

theorem common_cover (Z : ZF X) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hm : Probability μ c w) (hp : Prefix P n c w) (hH : PowerOf H n c)
    (hd : ProductOf d H c) (hF : Graph F w)
    (tests : ∀ i t, Get F i t → MapTo t d c ∧ ManyThin P n t c w) :
    ∃ e A, NullBorel μ e c w ∧ Large P n A c w ∧
      ∀ x, MapTo x n c → x ∈ₘ A → ∀ i t, Get F i t → FirstGood t x e c w := by
  have arms (i t : X) (g : Get F i t) : FirstArm P n t c w := by
    obtain ⟨m,thin⟩ := tests i t g
    exact IU892Transfer.first_arm Z hw hc ad hp hH hd m thin
  obtain ⟨G,hG,nulls,covers⟩ := choose_hulls Z hw ad hc hm hp.1 hH hF arms
  obtain ⟨e,un⟩ := Z.collect hG
  have ne := IU892Transfer.null_sequence Z hw hm hG nulls un
  obtain ⟨B,hB,r⟩ := good_graph Z hF H e c
  have large (i a : X) (g : Get B i a) : Large P n a c w := by
    have hi := hB.domain g
    obtain ⟨t,gt⟩ := hF.2.1 i hi
    obtain ⟨b,gb⟩ := hG.2.1 i hi
    have sub : Sub b e := fun z zb => (un z).mpr ⟨i,b,hi,gb,zb⟩
    obtain ⟨U,u,good⟩ := covers i t b gt gb
    apply large_mono Z hw hp.1 u
    intro x hx h
    exact (r i t a gt g x).mpr ⟨(hH x).mpr hx,good_up sub ((good x hx).mp h)⟩
  obtain ⟨A,la,all⟩ := IU892Transfer.ordered_meets Z hw ad hc hp B hB large
  refine ⟨e,A,ne,la,fun x hx xa i t gt => ?_⟩
  obtain ⟨a,g⟩ := hB.2.1 i (hF.domain gt)
  exact ((r i t a gt g x).mp (all x hx xa i a g)).2

end IU891.Timed.RandomBank
