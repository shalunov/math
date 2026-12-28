import IU13BLJoined

namespace IU13B.ModelBT.Wadge.Projective.Columns
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
variable {M : ZFCModel.{0}}
  {A D H K T B P R S W U V X Y F t c f e a b x y i j k m n p q u v z : M.obj}
set_option maxHeartbeats 900000

/-! A single enumerated family of detecting covers for all exceptional
sections. The countable domain, indices and covers are internal. -/
structure Index (M : ZFCModel.{0}) (A D T K e c f : M.obj) : Prop where
  rows : M.Map e M.omega D
  allRows : M.Onto e M.omega D
  reals : M.sub D (M.power M.omega)
  covers : Book M M.omega (M.power M.omega) K
  list : M.Map c M.omega K
  allCovers : M.Onto c M.omega K
  cells : M.Map f M.omega (M.sUnion K)
  allCells : M.Onto f M.omega (M.sUnion K)
  read : ∀ i, M.mem i M.omega → ∀ F y, Linked M (M.power M.omega) F → Hits M K F →
    real M y → (∀ V O, M.mem V F → M.mem O T → M.mem y O → ∃ z, M.mem z V ∧ M.mem z O) →
    ∃ V, M.mem V F ∧ ∀ z, M.mem z V → (M.atPair A (M.app e i) z ↔ M.atPair A (M.app e i) y)

theorem cells_small (h : Book M M.omega X K) : M.AtMost (M.sUnion K) M.omega := by
  obtain ⟨r,t⟩ := M.relate K (M.sUnion K) (M.env K) (fun s => M.mem (s 1) (s 0)) (by int16410)
  change M.Rel K (M.sUnion K) r (fun i x => M.mem x i) at t
  obtain ⟨E,l,w⟩ := small_union t h.1 (fun i hi D d =>
    ZFCModel.trans (sub_bound (b := i) (fun _ a => ((d _).mp a).2)) (h.2 i hi).1)
  exact ZFCModel.trans (sub_bound (b := E) (fun _ p =>
    (w _).mpr ⟨p,(M.laws.union_spec _ _).mp p⟩)) l

theorem make_index (top : ∀ U, M.mem U T ↔ CantorOpen M U)
    (sigma : Generated M (M.power M.omega) T B) (sec : Sections M (M.power M.omega) B A)
    (count : M.AtMost D M.omega) (sub : M.sub D (M.power M.omega)) (ne : ∃ x, M.mem x D) :
    ∃ K e c f, Index M A D T K e c f := by
  obtain ⟨e,me,oe⟩ := onto_of_small count ne
  let C := M.power M.omega
  obtain ⟨r,l⟩ := M.relate M.omega B (push e (push C (M.env A)))
    (fun s => ∃ x, M.atPair (s 2) (s 0) x ∧ SectionAt M (s 3) (s 4) x (s 1))
    (by unfold SectionAt; int16410)
  change M.Rel M.omega B r (fun i E => ∃ x, M.atPair e i x ∧ SectionAt M C A x E) at l
  obtain ⟨s,ms,hs⟩ := select l (fun i hi => by
    obtain ⟨E,hE,eq⟩ := sec _ (sub _ (me.2 _ hi).1)
    exact ⟨E,hE,_,(me.2 _ hi).2,eq⟩)
  obtain ⟨g,v⟩ := M.relate C C (M.env C) (fun s => s 0 = s 1) (by int16410)
  obtain ⟨H,mH,id⟩ := select v (fun _ h => ⟨_,h,rfl⟩)
  change ∀ x, real M x → x = M.app H x at id
  obtain ⟨J,j,d⟩ := collect_books ms (fun _ h => Rank.detect mH top sigma h)
  obtain ⟨K,c,k,p,mc,oc⟩ := enumerate_book j
  have z := M.laws.infinity.1.1
  obtain ⟨x,hx⟩ := ne
  obtain ⟨V,a,_⟩ := (k.2 _ (mc.2 _ z).1).2.2 _ (sub _ hx)
  obtain ⟨f,mf,of'⟩ := onto_of_small (cells_small k)
    ⟨V,(M.laws.union_spec _ _).mpr ⟨_,(mc.2 _ z).1,a⟩⟩
  refine ⟨_,_,_,_,⟨me,oe,sub,k,mc,oc,mf,of',?_⟩⟩
  intro i hi F y link hit hy cl
  obtain ⟨E,q,_,read⟩ := d i hi
  obtain ⟨V,hV,test⟩ := read F y link (hit_sub (hit_sub hit p) q) hy (by
    intro D O u h w
    obtain ⟨a,ha,b⟩ := cl D O u h w
    have r := link.2.1 _ u _ ha
    exact ⟨_,ha,(inv_iff mH r).mpr (id _ r ▸ b)⟩)
  obtain ⟨r,t,spec⟩ := hs i hi
  rw [←map_at me t] at spec
  refine ⟨V,hV,fun a ha => ?_⟩
  have r := link.2.1 _ hV _ ha
  have w := test a ha
  rw [inv_iff mH r,←id _ r,spec,spec,and_iff_right r,and_iff_right (show M.mem y C from hy)] at w
  exact w

end IU13B.ModelBT.Wadge.Projective.Columns
