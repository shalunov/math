import IU11121SamplerMap
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def NullSection (V : ZFCModel.{0}) (i l a x : V.obj) :=
  ∃ d, SectionAt V.toSets i a x d ∧ V.app l d = V.empty

theorem section_eq (hs : SectionAt V.toSets y a x s) (hr : SectionAt V.toSets y a x r) :
    s = r := V.laws.ext _ _ fun z => (hs z).trans (hr z).symm

theorem sampler_events (sig : Sigma V.toSets i b) (sy : Sigma V.toSets y c)
    (prod : Product V.toSets i b y c p d) (sam : Sampler V.toSets i b l y c Q w e t)
    (ha : V.mem a d) :
    ∃ v g h, V.mem v e ∧ V.Map g i c ∧ V.Map h i b ∧
      (∀ x z, V.mem x i → V.mem z i → (V.mem (V.ordered x z) v ↔
        V.mem (V.ordered x (V.app t (V.ordered x z))) a)) ∧
      (∀ x, V.mem x i → SectionAt V.toSets y a x (V.app g x) ∧
        SectionAt V.toSets i v x (V.app h x) ∧
        V.app l (V.app h x) = V.app (V.app Q x) (V.app g x)) ∧
      (∀ μ, AE V.toSets i b μ (VerticalNull V.toSets y Q a) ↔ AE V.toSets i b μ (NullSection V i l v)) ∧
      ∀ s f, V.Map s i i → Read V.toSets i y s t f →
        (Hit V.toSets i f a ↔ Hit V.toSets i s v) ∧
        ∀ μ, AE V.toSets i b μ (fun x => ¬ V.mem (V.ordered x (V.app f x)) a) ↔
          AE V.toSets i b μ (fun x => ¬ V.mem (V.ordered x (V.app s x)) v) := by
  obtain ⟨u,mu,ev⟩ := sampler_map sig prod sam
  obtain ⟨v,hv,pr⟩ := mu.2 _ ha
  obtain ⟨g,mg,ag⟩ := sections sy prod ha
  obtain ⟨h,mh,vh⟩ := sections sig sam.1 hv
  have val (x z) (hx : V.mem x i) (hz : V.mem z i) :
      V.mem (V.ordered x z) v ↔ V.mem (V.ordered x (V.app t (V.ordered x z))) a := by
    rw [pr,ev _ _ hx hz,and_iff_right ((sam.1.1 _).mpr ⟨x,z,hx,hz,rfl⟩)]
  have law (x) (hx : V.mem x i) : V.app l (V.app h x) = V.app (V.app Q x) (V.app g x) := by
    obtain ⟨r,_,er,rr⟩ := sam.2.2 x _ hx (mg.2 _ hx).1
    have eq : V.app h x = r := by
      apply V.laws.ext
      intro z
      rw [vh _ hx,rr]
      apply and_congr_right
      intro hz
      rw [val _ _ hx hz,ag _ hx,and_iff_right
        (sam.2.1.1.2 _ ((sam.1.1 _).mpr ⟨_,_,hx,hz,rfl⟩)).1]
    rwa [eq]
  refine ⟨v,g,h,hv,mg,mh,val,fun x hx => ⟨ag x hx,vh x hx,law x hx⟩,?_,?_⟩
  · intro μ
    refine exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun hx => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨s,hs,eq⟩
      exact ⟨_,vh _ hx,by rw [law _ hx,section_eq (V := V) (ag _ hx) hs,eq]⟩
    rintro ⟨s,hs,eq⟩
    exact ⟨_,ag _ hx,by rw [← law _ hx,section_eq (V := V) (vh _ hx) hs,eq]⟩
  intro s f ms rf
  have link (x) (hx : V.mem x i) :
      V.mem (V.ordered x (V.app f x)) a ↔ V.mem (V.ordered x (V.app s x)) v := by
    rw [rf.2 _ hx,val _ _ hx (ms.2 _ hx).1]
  exact ⟨exists_congr fun _ => and_congr_right (link _),fun _ =>
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun hx => imp_congr_right fun _ => not_congr (link _ hx)⟩

end
end IU11121.Spectra
