import IU633CoverAD
import IU633Select
open IU16410 IU823FO Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {K Q A : M.obj}

/-- Lemma 6.3.3, actual quotient of the model's binary graphs by eventual equality.
Every set, index, graph, interval, cardinal comparison and retained tag is internal. -/
theorem printed_rectangles_6_3_3 (ad : AD M)
    (hq : (model M).quotient M.omega M.empty (1 : N M).v Q)
    (k : (model M).ordinal K) (o : M.mem M.omega K)
    (card : ∀ a, M.mem a K → ¬ (model M).full K a)
    (ha : (model M).full (cart M Q K) A) :
    (model M).rectangles M.omega Q K A := by
  have ar := arithmetic k o card
  obtain ⟨F,U,D,f,a,u,s,c,j⟩ := internal_family hq k (TailGame.squareAD ad Q)
    (perfect (PerfectGame.perfectSet ad)) (noCoverAD ad) ha
  have h := union_full ar s c j
  refine ⟨⟨F,U,f,a,u,h⟩,regular ar f a u h,?_⟩
  rintro ⟨g,eg,hg⟩ P hp
  obtain ⟨d,ed⟩ := hp.1
  obtain ⟨e,ee⟩ := count_image (sndDef (V.root M)) f
  have base : Cover M Q K A F U P d e g := ⟨ar,a,u,h,hp,ed,ee,eg,hg⟩
  exact ⟨keep M d e g K,base.retained⟩

/-- Explicit recipient for a fixed countable partition, including unoccupied intervals. -/
theorem interval_recipient (ad : AD M)
    (hq : (model M).quotient M.omega M.empty (1 : N M).v Q)
    (k : (model M).ordinal K) (o : M.mem M.omega K)
    (card : ∀ a, M.mem a K → ¬ (model M).full K a)
    (ha : (model M).full (cart M Q K) A)
    (cf : (model M).omegaCofinal M.omega K)
    (P : M.obj) (p : (model M).partition M.omega K P) :
    ∃ T, (model M).retained Q K A P T :=
  (printed_rectangles_6_3_3 ad hq k o card ha).2.2 cf P p

end IU633FO
