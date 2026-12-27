import StemTags
/-! An internal finite set of cells is represented by the bounded binary
word of their distinct numerical indices. Readback is extensional. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {B T W f s d : V.obj}

def Indexed (V : ZFCModel.{0}) (f s d : V.obj) :=
  ∀ n, V.mem n d ↔ ∃ t, V.mem t s ∧ V.atPair f t n

theorem finite_word (m : V.Map f B V.omega) (w : Words V W) (fin : FiniteSet V s) :
    ∃ d, V.mem d W ∧ Indexed V f s d := by
  obtain ⟨d,h⟩ := V.cut V.omega (push f (V.env s))
    (fun a => ∃ t, V.mem t (a 2) ∧ V.atPair (a 1) t (a 0)) (by int16410)
  have p : Indexed V f s d := by
    intro n
    refine (h _).trans ⟨And.right,fun r => ⟨?_,r⟩⟩
    obtain ⟨t,_,v⟩ := r
    exact (pair_domain m v).2
  have a : FiniteSet V d := by
    refine finite_cover (R := f) fin (fun _ l => (p _).mp l) ?_
    intro x _ U u
    exact one_fiber (fun _ _ a b =>
      (map_at m ((u _).mp a).2).symm.trans (map_at m ((u _).mp b).2))
  exact ⟨d,(w _).mpr (finite_max a (fun _ l => ((h _).mp l).1)),p⟩

theorem read_index (m : V.Map f B V.omega) (j : V.InjOn f B) (b : V.sub s B)
    (p : Indexed V f s d) {x : V.obj} (hx : V.mem x B) :
    V.mem (V.app f x) d ↔ V.mem x s := by
  rw [p]
  constructor
  · rintro ⟨y,hy,h⟩
    exact j _ _ (b _ hy) hx (map_at m h) ▸ hy
  · exact fun h => ⟨x,h,(m.2 _ hx).2⟩

theorem finite_subsets (count : Count V B)
    (a : ∀ s, V.mem s T → V.sub s B ∧ FiniteSet V s) : Count V T := by
  obtain ⟨f,m,i⟩ := count
  obtain ⟨W,w,c⟩ := words V
  obtain ⟨R,r⟩ := V.relate T W (V.env f)
    (fun z => Indexed V (z 2) (z 0) (z 1)) (by unfold Indexed; int16410)
  change V.Rel T W R (Indexed V f) at r
  refine trans (disjoint_codes r (fun _ h => finite_word m w (a _ h).2) ?_) c
  intro s t d hs ht _ p q
  have b := (a _ hs).1
  have e := (a _ ht).1
  apply V.laws.ext
  intro x
  exact ⟨fun h => (read_index m i e q (b _ h)).mp ((read_index m i b p (b _ h)).mpr h),
    fun h => (read_index m i b p (e _ h)).mp ((read_index m i e q (e _ h)).mpr h)⟩

theorem stems_count {A : Stock V} (h : ValidStems A T) : Count V T := by
  obtain ⟨B,b,_,c⟩ := rounded_bank A
  exact finite_subsets c (fun _ hs => valid_sub h b hs)

theorem antichain_count {A : Stock V} {L D : V.obj}
    (m : V.Map f (C V) (C V))
    (edges : ∀ a b, V.atPair L a b ↔ Refines (second A f m) a b)
    (h : InternalAnti A L D) :
    ∃ T j, ValidStems A T ∧ Count V T ∧ Projection V D T j ∧ Count V D := by
  obtain ⟨T,t⟩ := valid_stems_exist A
  obtain ⟨j,p⟩ := stem_projection m edges h t
  have c := stems_count t
  exact ⟨T,j,t,c,p,trans (show V.AtMost D T from ⟨j,p.1,p.2.1⟩) c⟩

end IU13B2.Dyadic.StemCode
