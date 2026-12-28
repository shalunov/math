import IU11121RowsDiffuse
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem law_atomless (law : Law V i b μ p d ρ) : Atomless V.toSets i μ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,P,rank,op,lb,ds,_⟩ := law.2.2.2.2
  intro t ht
  obtain ⟨a,ma,pa,eq⟩ := ds.2 _ (singleton_event lb.1 ht)
  obtain ⟨ct,_,sub,_⟩ := (op t).mp ht
  exact eq.trans (rank_atomless P rank ct sub ma
    (fun z h => (singleton_iff V.laws _ _).mp ((pa _).mp h).2))

theorem image_bound (mf : V.Map f i y) (inj : V.InjOn f i) (sub : V.sub s i)
    (inside : ∀ z, V.mem z s → V.mem (V.app f z) e) : V.AtMost s e := by
  obtain ⟨T,hT⟩ := V.relate s e (V.env f) (fun z => V.atPair (z 2) (z 0) (z 1)) (by sets16410)
  apply disjoint_codes hT
  · exact fun _ m => ⟨_,inside _ m,(mf.2 _ (sub _ m)).2⟩
  exact fun _ _ _ m n _ h k => inj _ _ (sub _ m) (sub _ n)
    ((map_at mf h).trans (map_at mf k).symm)

variable {a₁ i₁ b₁ μ₁ p₁ d₁ ρ₁ X₁ Y₁ U₁ S₁ T₁ F₁ α₁ w₁ e₁ s₁ c₁ ν₁ : W.obj}

theorem uniform_size (cw : V.InfiniteCard w) (nw : V.Next w k)
    (pair : RichPair R i₁ b₁ μ₁ p₁ d₁ ρ₁ X₁ Y₁) (me : W.mem e₁ b₁)
    (pos : W.app μ₁ e₁ ≠ W.empty) :
    W.AtMost (R.old k) e₁ := by
  obtain ⟨_,_,gr⟩ := pair.2.2.1
  have my := gr.2.2.1
  have iy := gr.2.2.2.1
  have pr := pair.1.1.2.1
  obtain ⟨a,box⟩ := W.cartesian i₁ e₁
  have ma := pair.1.2.1.2.2.1 _ ⟨_,_,pr.1.2.1,me,box⟩
  have mx := (my.2 _ ((lift_mem R _ _).mpr nw.2.1)).1
  obtain ⟨l,sl,sm,_,hits⟩ := (pair.2.2.2.2 _ ma).2 _ mx
  have sec : SectionAt W.toSets i₁ a (W.app Y₁ (R.old w)) e₁ := by
    intro z
    rw [prod_mem box,and_iff_right mx]
    exact ⟨fun m => ⟨(W.laws.power_spec _ _).mp (pr.1.1 _ me) _ m,m⟩,And.right⟩
  have high := hits (fun ⟨_,h,zero⟩ => pos (section_eq h sec ▸ zero))
  obtain ⟨T,hT⟩ := W.cut (R.old k) (push Y₁ (W.env e₁))
    (fun z => ∃ v, W.atPair (z 1) (z 0) v ∧ W.mem v (z 2)) (by sets16410)
  have eq : Pre W.toSets (R.old k) Y₁ e₁ T := (pull_iff my).mp hT
  refine ZFCModel.trans (many_hits R cw nw sl sm ?_)
    (image_bound my iy (fun _ m => ((eq _).mp m).1) (fun _ m => ((eq _).mp m).2))
  intro J block
  obtain ⟨m,mm,meet⟩ := high _ block
  exact ⟨_,mm,(eq _).mpr ⟨(lift_mem R _ _).mpr (block.2.1 _ mm),((prod_mem box).mp meet).2⟩⟩

theorem diffuse_size (cw : V.InfiniteCard w) (nw : V.Next w k)
    (pair : RichPair R i₁ b₁ μ₁ p₁ d₁ ρ₁ X₁ Y₁)
    (pr : Probability W.toSets i₁ b₁ ν₁) (na : Atomless W.toSets i₁ ν₁)
    (me : W.mem e₁ b₁) (pos : W.app ν₁ e₁ ≠ W.empty) :
    W.AtMost (R.old k) e₁ := by
  obtain ⟨g,tr,inj⟩ := diffuse_injection pair.1.1 pr na
  obtain ⟨s,ms,pre,eq⟩ := tr.2 _ me
  exact ZFCModel.trans (uniform_size cw nw pair ms (fun h => pos (eq.symm.trans h)))
    (image_bound tr.1.1 inj (fun _ m => ((pre _).mp m).1) (fun _ m => ((pre _).mp m).2))

end
end IU11121.Spectra.FreshRows
