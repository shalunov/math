import IU11121CrossTable
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {b' c' f' g' : V.obj}

structure Lens (V : ZFCModel.{0}) (j x i y h p : V.obj) : Prop where
  mh : V.Map h i j
  ih : V.InjOn h i
  mp : V.Map p x y
  view : View V x i h p

variable (P : Data V j x b c f g) (Q : Data V i y b' c' f' g') (L' : Lens V j x i y h p)
include P Q L'

theorem Lens.meas : Meas V.toSets x b y b' p :=
  view_meas P.alg Q.alg L'.mh L'.ih L'.mp L'.view

theorem Lens.field_mass (ha : V.mem a c) (hd : V.mem d c')
    (uj : FiniteSubset V.toSets u j) (ca : Controls V x a u) (dis : Away V h i u)
    (mix : Mix V a x p d e) :
    V.mem e c ∧ ∃ A B C D : N V, 0 < B ∧ 0 < D ∧
      Weight A B (V.app g a) ∧ Weight C D (V.app g' d) ∧ Weight (A*C) (B*D) (V.app g e) := by
  have ax := P.sub (P.field ha)
  obtain ⟨dy,v,vi,cd⟩ := (Q.led.1 _).mp hd
  obtain ⟨w,wj,sw⟩ := join_slots uj vi L'.mh L'.ih
  have ex : V.sub e x := fun _ m => ((mix _).mp m).2.1
  have dep : Controls V x e w := by
    obtain ⟨t,pre⟩ := project_event (V := V) L'.mp d
    have ct := view_support P.alg.1 Q.alg.1 L'.mh L'.mp L'.view pre vi.1 cd wj.1 sw.right
    intro r s rx sx eq
    rw [mix,mix,← pre,← pre,ct r s rx sx eq,mono_controls ca sw.left r s rx sx eq]
  have he := (P.led.1 _).mpr ⟨ex,w,wj,dep⟩
  obtain ⟨aa,ta⟩ := tabulate V u a
  obtain ⟨dd,td⟩ := tabulate V v d
  obtain ⟨ee,te⟩ := tabulate V w e
  obtain ⟨U,su⟩ := V.map_space u V.two
  obtain ⟨W,sw'⟩ := V.map_space w V.two
  obtain ⟨T,st⟩ := V.map_space v V.two
  have top : Mix V x x p y x := fun r => ⟨fun m => ⟨m,m,(L'.mp.2 _ m).1⟩,And.left⟩
  have num := table_tensor P.alg.1 Q.alg.1 L'.mh L'.ih L'.mp L'.view uj vi wj sw dis ax dy ca cd ta td te mix
  have den := table_tensor P.alg.1 Q.alg.1 L'.mh L'.ih L'.mp L'.view uj vi wj sw dis
    (fun _ m => m) (fun _ m => m) (controls_space V x u) (controls_space V y v)
    (full_table P.alg.1 uj.1 su) (full_table Q.alg.1 vi.1 st) (full_table P.alg.1 wj.1 sw') top
  rw [P.same ha,P.same he,Q.same hd]
  refine ⟨he,_,_,_,_,space_pos uj.2 su,space_pos vi.2 st,value P.alg.1 P.led ax uj ca ta su,
    value Q.alg.1 Q.led dy vi cd td st,?_⟩
  rw [← num,← den]
  exact value P.alg.1 P.led ex wj dep te sw'

theorem Lens.field_exact (hd : V.mem d c') (pre : Pre V.toSets x p d t) :
    V.mem t c ∧ V.app g t = V.app g' d := by
  have ht := (P.led.1 _).mpr (view_field P.alg.1 Q.alg.1 L'.mh L'.ih L'.mp L'.view pre ((Q.led.1 _).mp hd))
  obtain ⟨_,v,vi,cd⟩ := (Q.led.1 _).mp hd
  obtain ⟨w,wj,sw⟩ := join_slots (finite_zero V j) vi L'.mh L'.ih
  have dis : Away V h i V.empty := fun _ _ => V.laws.empty_spec _
  have ax : V.sub x x := fun _ m => m
  have mix : Mix V x x p d t := fun r => (pre r).trans ⟨fun z => ⟨z.1,z⟩,And.right⟩
  have dy := Q.sub (Q.field hd)
  obtain ⟨U,su⟩ := V.map_space V.empty V.two
  obtain ⟨T,st⟩ := V.map_space v V.two
  obtain ⟨W,st'⟩ := V.map_space w V.two
  obtain ⟨dd,td⟩ := tabulate V v d
  obtain ⟨tt,tt'⟩ := tabulate V w t
  have top : Mix V x x p y x := fun r => ⟨fun m => ⟨m,m,(L'.mp.2 _ m).1⟩,And.left⟩
  have num := table_tensor P.alg.1 Q.alg.1 L'.mh L'.ih L'.mp L'.view (finite_zero V j) vi wj sw dis ax dy
    (controls_space V x _) cd (full_table P.alg.1 (finite_zero V j).1 su) td tt' mix
  have den := table_tensor P.alg.1 Q.alg.1 L'.mh L'.ih L'.mp L'.view (finite_zero V j) vi wj sw dis ax
    (fun _ m => m) (controls_space V x _) (controls_space V y v)
    (full_table P.alg.1 (finite_zero V j).1 su) (full_table Q.alg.1 vi.1 st) (full_table P.alg.1 wj.1 st') top
  have ct := view_support P.alg.1 Q.alg.1 L'.mh L'.mp L'.view pre vi.1 cd wj.1 sw.right
  have wt := value P.alg.1 P.led (P.sub (P.field ht)) wj ct tt' st'
  rw [num,den,mul_comm,mul_comm (number V U) (number V T)] at wt
  rw [P.same ht,Q.same hd]
  exact ⟨ht,weight_unique ((weight_scale (space_pos vi.2 st) (space_pos (finite_zero V j).2 su)).mp wt)
    (value Q.alg.1 Q.led dy vi cd td st)⟩

end
end IU11121.ProductSpace
