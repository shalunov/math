import IU11121RowsDigitSupport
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


theorem thin_null (pr : Probability V.toSets i b μ) (na : Atomless V.toSets i μ)
    (thin : ThinEvent V i a) (mx : V.mem x i) : NullSection V i μ a x := by
  by_cases h : ∃ y, V.mem y i ∧ V.atPair a x y
  · obtain ⟨y,my,xy⟩ := h
    refine ⟨_,?_,na y my⟩
    intro z
    rw [singleton_iff V.laws]
    exact ⟨by rintro rfl;exact ⟨my,xy⟩,fun m => thin _ _ _ mx m.1 my m.2 xy⟩
  exact ⟨_,fun z => iff_of_false (V.laws.empty_spec _) fun m => h ⟨z,m⟩,pr.2.2.2.1⟩

theorem diffuse_kernel (pr : Probability V.toSets i b μ) :
    ∃ Q, Kernel V.toSets i b i b Q ∧ ∀ x, V.mem x i → V.app Q x = μ := by
  obtain ⟨r,hr⟩ := V.relate i (V.singleton μ) (V.env μ) (fun s => s 1 = s 2) (by int16410)
  obtain ⟨Q,mQ,ev⟩ := select hr (fun _ _ => ⟨_,(singleton_iff V.laws _ _).mpr rfl,rfl⟩)
  have k (x) (mx : V.mem x i) : V.app Q x = μ := ev x mx
  refine ⟨Q,⟨⟨_,mQ⟩,fun x mx => by rw [k x mx];exact pr,?_⟩,k⟩
  intro a q _ _
  by_cases m : V.mem q (V.app μ a)
  · refine ⟨i,pr.1.2.1,fun x => ?_⟩
    exact ⟨fun mx => ⟨mx,by rw [k x mx];exact m⟩,And.left⟩
  refine ⟨_,sigma_empty pr.1,fun x => iff_of_false (V.laws.empty_spec _) ?_⟩
  rintro ⟨mx,r⟩
  rw [k x mx] at r
  exact m r

theorem diffuse_no_extreme (lb : Leb V.toSets i b μ) (na : Atomless V.toSets i μ)
    (all : ∀ y c p d Q, Standard V.toSets i b y c → Product V.toSets i b y c p d →
      Kernel V.toSets i b y c Q → ∃ f, Realizes V.toSets i b y p d μ Q f) :
    ¬ ForGraphs V.toSets i b μ (HasExtreme V.toSets) := by
  intro ex
  obtain ⟨p,d,prod⟩ := plane_events lb.2.1.1
  obtain ⟨Q,k,ev⟩ := diffuse_kernel lb.2.1
  have std := interval_standard lb
  obtain ⟨f,real⟩ := all _ _ _ _ _ std prod k
  obtain ⟨ν,h⟩ := ex _ _ _ _ _ std prod real.1
  obtain ⟨a,ma,z,thin⟩ := extreme_thin lb.1 prod h
  have pr := h.1.1
  have mp := pr.1.2.1
  have mt := inO (sigma_field pr.1) mp ma
  have pq := (real.2 _).mp h.1
  have no := pq.2.2 _ mt (by
    refine ⟨_,sigma_empty lb.2.1.1,lb.2.1.2.2.2.1,fun x mx _ => ?_⟩
    unfold VerticalNull
    rw [ev _ mx]
    exact thin_null lb.2.1 na thin mx)
  apply probability_full pr
  apply split_null V.laws pr mp ma z
  intro s _ dif
  have eq : s = omitE V p a := V.laws.ext _ _ fun y => (dif _).trans (onO _ _ _ y).symm
  exact eq.symm ▸ no

end
end IU11121.Spectra.FreshRows
